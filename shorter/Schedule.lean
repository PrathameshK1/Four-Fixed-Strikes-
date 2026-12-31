import shorter.Market

/-!
# Chronological schedule and exact counts

Each group has the four internal dates and one final slot. For an intermediate
group this slot is a bridge. For the last group it is K. The schedule is
duplicate-free and enumerates exactly the dates in the simultaneous tests.
-/

namespace Shorter
noncomputable section

abbrev Slot := ℕ × Phase

private def group (i : ℕ) (last : Slot) : List Slot :=
  [(i,.old .f), (i,.old .g), (i,.old .h), (i,.old .i), last]

private def prior : ℕ → List Slot
  | 0 => [(0,.old .opening)]
  | i+1 => prior i ++ group i (i,.old .j)

def schedule (n : ℕ) : List Slot := prior (n-2) ++ group (n-2) (n-1,.k)

def calls (n : ℕ) (slots : List Slot) : ℕ :=
  (slots.map fun d => (book n d.1 d.2).length).sum

private def before (m i : ℕ) : Phase → Prop
  | .old .opening => i = 0
  | .old _ => i < m
  | .k => False

private theorem mem_prior (m i : ℕ) (t : Phase) :
    (i,t) ∈ prior m ↔ before m i t := by
  induction m with
  | zero =>
    cases t with
    | old t => cases t <;> simp [prior,before]
    | k => simp [prior,before]
  | succ m ih =>
    rw [prior,List.mem_append,ih]
    cases t with
    | old t => cases t <;> simp [group,before] <;> omega
    | k => simp [group,before]

theorem mem_schedule {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (t : Phase) :
    (i,t) ∈ schedule n ↔ present n i t := by
  rw [schedule,List.mem_append,mem_prior]
  cases t with
  | old t => cases t <;> simp [group,before,present,Four.present] <;> omega
  | k => simp [group,before,present]

private theorem prior_nodup (m : ℕ) : (prior m).Nodup := by
  induction m with
  | zero => simp [prior]
  | succ m ih =>
    rw [prior]
    refine ih.append (by simp [group]) ?_
    rw [List.disjoint_left]
    rintro ⟨i,t⟩ hi ht
    rw [mem_prior] at hi
    cases t with
    | old t => cases t <;> simp [group,before] at ht hi <;> omega
    | k => exact hi

theorem schedule_nodup (n : ℕ) : (schedule n).Nodup := by
  refine (prior_nodup (n-2)).append (by simp [group]) ?_
  rw [List.disjoint_left]
  rintro ⟨i,t⟩ hi ht
  rw [mem_prior] at hi
  cases t with
  | old t => cases t <;> simp [group,before] at ht hi <;> omega
  | k => exact hi

private theorem calls_append (n : ℕ) (a b : List Slot) :
    calls n (a ++ b) = calls n a + calls n b := by
  simp [calls,List.sum_append]

private theorem prior_counts (n m : ℕ) :
    (prior m).length = 5*m+1 ∧ calls n (prior m) = 10*m+1 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [prior,List.length_append,calls_append,ih.1,ih.2]
    have h : calls n (group m (m,.old .j)) = 10 := rfl
    rw [h,show (group m (m,.old .j)).length = 5 from rfl]
    constructor <;> omega

theorem counts (n : ℕ) (hn : 2 ≤ n) :
    (schedule n).length = 5*n-4 ∧ calls n (schedule n) = 10*n-9 := by
  obtain ⟨hd,hc⟩ := prior_counts n (n-2)
  rw [schedule,List.length_append,calls_append,hd,hc]
  rw [show calls n (group (n-2) (n-1,.k)) = 10 from rfl,
    show (group (n-2) (n-1,.k)).length = 5 from rfl]
  constructor <;> omega

/-- Every pair of dates in chronological order satisfies the calendar test. -/
def follows (v : Path) (a b : Slot) : Prop :=
  Four.Calendar (date v a.1 a.2) (date v b.1 b.2)

private def Through (v : Path) (l : List Slot) (x : Slot) : Prop :=
  l.Pairwise (follows v) ∧ ∀ a ∈ l, follows v a x

variable {v : Path} {l : List Slot} {x y : Slot} {n : ℕ}

private theorem Through.finish (h : Through v l x) : (l ++ [x]).Pairwise (follows v) := by
  rw [List.pairwise_append]
  exact ⟨h.1,by simp,by simpa using h.2⟩

private theorem Through.next (h : Through v l x) (hx : follows v x y) :
    Through v (l ++ [x]) y := by
  refine ⟨h.finish,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact fun k hk => (h.2 a ha k hk).trans (hx k hk)
  · obtain rfl := List.mem_singleton.mp ha
    exact hx

private theorem internal (h : Market n v) {i : ℕ} (hi : i < n-1)
    (hp : Through v l (i,.old .f)) (ht : Four.Calendar (v.blk i).I (date v x.1 x.2)) :
    Through v (l ++ [(i,.old .f),(i,.old .g),(i,.old .h),(i,.old .i)]) x := by
  obtain ⟨fg,gh,hii⟩ := h.inside i hi
  have a := hp.next (y := (i,.old .g)) fg
  have b := a.next (y := (i,.old .h)) gh
  have c := b.next (y := (i,.old .i)) hii
  simpa using c.next (y := x) ht

private theorem prior_through (h : Market n v) (m : ℕ) (hm : m ≤ n-2) :
    Through v (prior m) (m,.old .f) := by
  induction m with
  | zero =>
    refine ⟨by simp [prior],?_⟩
    simpa [prior,follows,date,Four.date] using h.start
  | succ m ih =>
    obtain ⟨ij,jf⟩ := h.across m (by omega)
    have p := internal h (i := m) (x := (m,.old .j)) (by omega) (ih (by omega)) ij
    simpa [prior,group] using p.next (y := (m+1,.old .f)) jf

theorem Market.calendars (h : Market n v) (hn : 2 ≤ n) :
    (schedule n).Pairwise (follows v) := by
  have p := internal h (i := n-2) (x := (n-1,.k)) (by omega)
    (prior_through h _ le_rfl) h.finish
  simpa [schedule,group] using p.finish

/-- A date's index in the published quote table, starting at zero. -/
def serial : Slot → ℕ
  | (_, .old .opening) => 0
  | (i, .old .f) => 5*i+1
  | (i, .old .g) => 5*i+2
  | (i, .old .h) => 5*i+3
  | (i, .old .i) => 5*i+4
  | (i, .old .j) => 5*i+5
  | (i, .k) => 5*i

private theorem run_five (a : ℕ) :
    List.range (a+5) = List.range a ++ [a, a+1, a+2, a+3, a+4] := by
  simp [List.range_succ]

private theorem prior_serial (m : ℕ) :
    (prior m).map serial = List.range (5*m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prior,List.map_append,ih,show 5*(m+1)+1 = 5*m+1+5 by omega,run_five]
    rfl

theorem serials {n : ℕ} (hn : 2 ≤ n) :
    (schedule n).map serial = List.range (5*n-4) := by
  rw [schedule,List.map_append,prior_serial,show 5*n-4 = 5*(n-2)+1+5 by omega,run_five]
  simp only [group,List.map_cons,List.map_nil,serial]
  rw [show 5*(n-1)=5*(n-2)+1+4 by omega]

theorem chronological {n : ℕ} (hn : 2 ≤ n) :
    (schedule n).Pairwise (fun a b => serial a < serial b) := by
  have h : ((schedule n).map serial).Pairwise (fun a b => a < b) := by
    rw [serials hn]; exact List.pairwise_lt_range
  exact List.pairwise_map.mp h

end
end Shorter
