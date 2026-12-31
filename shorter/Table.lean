import shorter.Final
import four.RealMarks

/-!
# The quote table as an independent input

The deletion rounds below use only the list of dated contracts, their two
prices, a joint law at each date, and chronological calendar comparisons.
No hidden equality from a block proof is assumed. Both implications hold
at every round even when the current face is empty.
-/
namespace Shorter
noncomputable section

structure Sheet where
  m : ℝ
  row : Slot → Four.Row

def rowsOf (v : Path) : Sheet := ⟨v.m, fun d => date v d.1 d.2⟩
def pathOf (n : ℕ) (s : Sheet) : Path :=
  ⟨⟨s.m, s.row (0,.old .opening),
    fun i => ⟨s.row (i,.old .f), s.row (i,.old .g), s.row (i,.old .h),
               s.row (i,.old .i), s.row (i,.old .j)⟩⟩,s.row (n-1,.k)⟩

def Agrees (n : ℕ) (s : Sheet) (v : Path) :=
  s.m = v.m ∧ ∀ d ∈ schedule n, s.row d = date v d.1 d.2

theorem agrees_rows (n : ℕ) (v : Path) : Agrees n (rowsOf v) v :=
  ⟨rfl,fun _ _ => rfl⟩

theorem agrees_path {n : ℕ} (hn : 2 ≤ n) (s : Sheet) : Agrees n s (pathOf n s) := by
  refine ⟨rfl,?_⟩
  rintro ⟨i,t⟩ hd
  rw [mem_schedule hn] at hd
  cases t with
  | old t =>
    cases t
    · change i = 0 at hd
      subst i; rfl
    all_goals rfl
  | k =>
    change i = n-1 at hd
    subst i; rfl

def FullState (n m : ℝ) (p : Four.Row) : Prop :=
  Four.RealLegal p ∧ p.mass = 6400*n ∧ p.C 0 = m

theorem toState (n m : ℝ) (p : Four.Row) : FullState n m p ↔ Four.State n m p := by
  simp only [FullState, Four.State, Four.real_iff]

def FitsTable (n : ℕ) (s : Sheet) : Prop :=
  (125120*(n:ℝ) ≤ s.m ∧ s.m ≤ 126720*(n:ℝ)) ∧
  (∀ d ∈ schedule n, FullState n s.m (s.row d) ∧
    ∀ q ∈ book n d.1 d.2,
      q.lower n ≤ (s.row d).F q.strike ∧ (s.row d).F q.strike ≤ q.upper n) ∧
  ∀ a ∈ schedule n, ∀ b ∈ schedule n, serial a < serial b →
    Four.Calendar (s.row a) (s.row b)

def tableFace (n : ℕ) : ℕ → Sheet → Prop
  | 0, s => FitsTable n s
  | j+1, s => tableFace n j s ∧ ∀ d ∈ schedule n,
    ((∀ a, tableFace n j a → (a.row d).low = 0) → (s.row d).zero = 0) ∧
    ((∀ a, tableFace n j a → (a.row d).high = 0) → (s.row d).excess = 0)

private theorem ordered {R : Slot → Slot → Prop} {l : List Slot}
    (h : l.Pairwise (fun a b => serial a < serial b)) (g : l.Pairwise R)
    {a b : Slot} (ha : a ∈ l) (hb : b ∈ l) (hlt : serial a < serial b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h g
    rcases List.mem_cons.mp ha with rfl | htail
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (lt_irrefl _ hlt)
      · exact g.1 b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim ((not_lt.mpr (h.1 _ htail).le) hlt)
      · exact ih h.2 g.2 htail hb

private theorem read_calendar {n : ℕ} {v : Path} (hn : 2 ≤ n)
    (h : ∀ a ∈ schedule n, ∀ b ∈ schedule n, serial a < serial b → follows v a b)
    (i j : ℕ) (r t : Phase) (ha : present n i r) (hb : present n j t)
    (hl : serial (i,r) < serial (j,t)) :
    Four.Calendar (date v i r) (date v j t) :=
  h _ ((mem_schedule hn i r).mpr ha) _ ((mem_schedule hn j t).mpr hb) hl

theorem table_iff {n : ℕ} {s : Sheet} {v : Path} (hn : 2 ≤ n) (e : Agrees n s v) :
    FitsTable n s ↔ Market n v := by
  simp only [FitsTable, toState]
  constructor
  · rintro ⟨init,listed,cals⟩
    have h : ∀ a ∈ schedule n, ∀ b ∈ schedule n, serial a < serial b → follows v a b := by
      intro a ha b hb ht
      have hb' := cals a ha b hb ht
      rw [e.2 a ha,e.2 b hb] at hb'
      exact hb'
    have h0 := @read_calendar _ _ hn h
    rw [e.1] at init
    refine ⟨init,?_,?_,?_,?_,?_⟩
    · intro i t ht
      have hk := (mem_schedule hn i t).mpr ht
      have hh := listed (i,t) hk
      rw [e.1,e.2 _ hk] at hh
      exact ⟨hh.1,fun q hq => (Quote.interval ..).mpr (hh.2 q hq)⟩
    · exact h0 0 0 (.old .opening) (.old .f) rfl (show 0 < n-1 by omega) (by decide)
    · intro i hi
      exact ⟨h0 i i (.old .f) (.old .g) hi hi (by simp [serial]),
             h0 i i (.old .g) (.old .h) hi hi (by simp [serial]),
             h0 i i (.old .h) (.old .i) hi hi (by simp [serial])⟩
    · intro i hi
      exact ⟨h0 i i (.old .i) (.old .j) (show i < n-1 by omega) hi (by simp [serial]),
             h0 i (i+1) (.old .j) (.old .f) hi hi (by simp only [serial]; omega)⟩
    · exact h0 (n-2) (n-1) (.old .i) .k (show n-2 < n-1 by omega) rfl
              (by simp only [serial]; omega)
  · intro hv
    refine ⟨by rw [e.1]; exact hv.initial,?_,?_⟩
    · rintro ⟨i,t⟩ ht
      rw [e.1,e.2 _ ht]
      have hh := hv.listing _ _ ((mem_schedule hn i t).mp ht)
      exact ⟨hh.1,fun q hq => (Quote.interval ..).mp (hh.2 q hq)⟩
    · intro a ha b hb hl
      rw [e.2 _ ha,e.2 _ hb]
      exact ordered (chronological hn) (hv.calendars hn) ha hb hl

theorem tableFace_iff {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {s : Sheet} {v : Path}
    (e : Agrees n s v) : tableFace n j s ↔ face n j v := by
  induction j generalizing s v with
  | zero => exact table_iff hn e
  | succ j ih =>
    rw [tableFace,face,ih e]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro rule i t hp
      have hd := (mem_schedule hn i t).mpr hp
      have g := rule (i,t) hd
      rw [e.2 (i,t) hd] at g
      constructor
      · intro vanish
        apply g.1
        intro a ha
        rw [(agrees_path hn a).2 (i,t) hd]
        exact vanish _ ((ih (agrees_path hn a)).mp ha)
      · intro vanish
        apply g.2
        intro a ha
        rw [(agrees_path hn a).2 (i,t) hd]
        exact vanish _ ((ih (agrees_path hn a)).mp ha)
    · rintro rule ⟨i,t⟩ hd
      have g := rule i t ((mem_schedule hn i t).mp hd)
      rw [e.2 (i,t) hd]
      exact ⟨fun vanish => g.1 fun u hu =>
          vanish (rowsOf u) ((ih (agrees_rows n u)).mpr hu),
        fun vanish => g.2 fun u hu =>
          vanish (rowsOf u) ((ih (agrees_rows n u)).mpr hu)⟩

/-- The chronological list, read as interval quotes, has first empty
face n. The survivor at every earlier round has positive final shadow
mass away from zero. All initial feasible assignments agree on the mean. -/
theorem table_depth (n : ℕ) (hn : 2 ≤ n) :
    (∀ s, FitsTable n s → s.m = 126720*(n:ℝ)) ∧
    (∀ j < n, ∃ s, tableFace n j s ∧ (s.row (n-1,.k)).zero < 6400*(n:ℝ)) ∧
    (∀ j, (¬ ∃ s, tableFace n j s) ↔ n ≤ j) := by
  have b := refinement n hn
  refine ⟨fun s hs => b.fixed _ ((table_iff hn (agrees_path hn s)).mp hs),?_,?_⟩
  · intro j hj
    obtain ⟨v,hv,hz⟩ := b.live _ hj
    exact ⟨rowsOf v,(tableFace_iff hn j (agrees_rows n v)).mpr hv,hz⟩
  · intro j
    rw [← b.failure j]
    exact not_congr ⟨fun ⟨s,hs⟩ => ⟨pathOf n s,(tableFace_iff hn j (agrees_path hn s)).mp hs⟩,
      fun ⟨v,hv⟩ => ⟨rowsOf v,(tableFace_iff hn j (agrees_rows n v)).mpr hv⟩⟩

#print axioms tableFace_iff
#print axioms table_depth
end
end Shorter
