import shorter.CapDepth
import shorter.Export

/-!
# A statement directly about finite laws and generated prices

No hidden ray, no assumed block equalities. We read the integer quotes
at their actual strikes, in units of 1/7 before normalization by 6400 n.
The two point-mass coordinates are an actual shadow and an adjusted
settlement. Only temporary zero shadows are eligible for deletion.
-/
namespace Shorter.Capped
noncomputable section
open Four (Row grid)

structure Model where
  m : ℝ
  law : Slot → List Atom

def Model.C (b : Model) (d : Slot) (k : ℝ) := total (fun a => max (a.y-k) 0) (b.law d)
def Model.F (b : Model) (d : Slot) (k : ℕ) := total (fun a => max (a.s-k) 0) (b.law d)
def Model.atNode (b : Model) (d : Slot) (k : ℝ) :=
  total (fun a => if a.y = k then 1 else 0) (b.law d)

def Fits (h : ℝ) (n : ℕ) (b : Model) : Prop :=
  ((Export.initial n).1 / (7:ℝ) ≤ b.m ∧ b.m ≤ (Export.initial n).2 / (7:ℝ)) ∧
  (∀ d ∈ schedule n,
    (∀ a ∈ b.law d, Valid h a) ∧ total (fun _ => 1) (b.law d) = 6400*n ∧
    b.C d 0 = b.m ∧
    ∀ x ∈ (Export.tickbook n d.1 d.2).map Export.decode,
      x.2.1 ≤ b.F d x.1 ∧ b.F d x.1 ≤ x.2.2) ∧
  ∀ a ∈ schedule n, ∀ c ∈ schedule n, serial a < serial c →
    (∀ k ∈ grid, b.C a k ≤ b.C c k) ∧ b.C a (27+h) ≤ b.C c (27+h)

def physical (h : ℝ) (n : ℕ) : ℕ → Model → Prop
  | 0, b => Fits h n b
  | j+1, b => physical h n j b ∧ ∀ d ∈ schedule n,
    ((∀ a, physical h n j a → a.atNode d 6 = 0) → b.atNode d 0 = 0)

def same (h : ℝ) (n : ℕ) (b : Model) (v : Path) : Prop :=
  b.m = v.m ∧ ∀ d ∈ schedule n, Writes h (b.law d) (date v d.1 d.2)

variable {h : ℝ} {n j : ℕ} {b : Model} {v : Path}

lemma grid_hi {k : ℕ} (hk : k ∈ grid) : k ≤ 27 := by simp [grid] at hk; omega

lemma strike_hi {n i : ℕ} {t : Phase} {q : Quote} (hq : q ∈ book n i t) : q.strike ≤ 21 := by
  cases t with
  | old t =>
    cases t <;> simp [book] at hq <;>
      first | (subst q; norm_num [Quote.strike])
            | (rcases hq with rfl|rfl|rfl <;> norm_num [Quote.strike])
  | k =>
    simp [book] at hq
    rcases hq with rfl|rfl <;> norm_num [Quote.strike]

theorem represents (hh : 0 < h) (hn : 2 ≤ n) (e : same h n b v) :
    Fits h n b ↔ start h n v := by
  have mapFit : Fits h n b ↔ FitsTable n (rowsOf v) := by
    simp only [Fits,FitsTable,(Export.initial_spec n).1,(Export.initial_spec n).2,
      Export.tickbook_spec,List.forall_mem_map,e.1,rowsOf]
    apply and_congr_right
    intro _
    apply and_congr
    · apply forall_congr'
      intro d
      apply forall_congr'
      intro hd
      have w := e.2 d hd
      have z := indicators hh w
      have a : b.C d 0 = (date v d.1 d.2).C 0 := by
        simpa [Model.C] using (shadow (k:=0) hh w (by decide))
      simp only [FullState,(necessary hh w).1,z.1,a,true_and,and_assoc]
      rw [and_iff_right (all_valid hh w)]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      rw [Model.F,settlement hh w (strike_hi hq)]
    · apply forall_congr'
      intro a
      apply forall_congr'
      intro ha
      apply forall_congr'
      intro c
      apply forall_congr'
      intro hc
      apply forall_congr'
      intro _
      have wa := e.2 a ha
      have wc := e.2 c hc
      simp only [Model.C,endpoint hh wa,endpoint hh wc,le_refl,and_true,Four.Calendar]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      rw [shadow hh wa (grid_hi hk),shadow hh wc (grid_hi hk)]
  rw [mapFit,table_iff hn (agrees_rows n v)]
  exact ⟨fun m => ⟨m,fun i t ht =>
    (necessary hh (e.2 (i,t) ((mem_schedule hn i t).mpr ht))).2⟩,And.left⟩

theorem lift_model (hh : 0 < h) (hn : 2 ≤ n) (s : start h n v) : ∃ b, same h n b v := by
  have a (d : Slot) : ∃ xs, d ∈ schedule n → Writes h xs (date v d.1 d.2) := by
    by_cases hd : d ∈ schedule n
    · have z := (mem_schedule hn d.1 d.2).mp hd
      obtain ⟨xs,w⟩ := (realizable hh).mpr
        ⟨(Four.real_iff _).mpr (s.1.listing d.1 d.2 z).1.1,s.2 d.1 d.2 z⟩
      exact ⟨xs,fun _ => w⟩
    · exact ⟨[],fun h' => False.elim (hd h')⟩
  exact ⟨⟨v.m,fun d => Classical.choose (a d)⟩,rfl,fun d => Classical.choose_spec (a d)⟩

theorem compress (hn : 2 ≤ n) (s : Fits h n b) : ∃ v, same h n b v := by
  have a (d : Slot) : ∃ p, d ∈ schedule n → Writes h (b.law d) p := by
    by_cases hd : d ∈ schedule n
    · obtain ⟨p,w⟩ := encodes (s.2.1 d hd).1
      exact ⟨p,fun _ => w⟩
    · exact ⟨Four.ray 0,fun h' => False.elim (hd h')⟩
  let sheet : Sheet := ⟨b.m,fun d => Classical.choose (a d)⟩
  refine ⟨pathOf n sheet,rfl,?_⟩
  intro d hd
  rw [← (agrees_path hn sheet).2 d hd]
  exact Classical.choose_spec (a d) hd

theorem physical_fits (u : physical h n j b) : Fits h n b := by
  induction j with
  | zero => exact u
  | succ _ ih => exact ih u.1

theorem models (hh : 0 < h) (hn : 2 ≤ n) (e : same h n b v) (j : ℕ) :
    physical h n j b ↔ stage h n j v := by
  induction j generalizing b v with
  | zero => exact represents hh hn e
  | succ j ih =>
    rw [physical,stage,ih e]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro rule i t ht low
      have hd := (mem_schedule hn i t).mpr ht
      rw [← (indicators hh (e.2 (i,t) hd)).2.1]
      apply rule (i,t) hd
      intro a ha
      obtain ⟨u,eu⟩ := compress hn (physical_fits ha)
      exact (indicators hh (eu.2 _ hd)).2.2.1.trans (low _ ((ih eu).mp ha))
    · rintro rule ⟨i,t⟩ hd low
      have ht := (mem_schedule hn i t).mp hd
      apply (indicators hh (e.2 (i,t) hd)).2.1.trans
      apply rule i t ht
      intro u hu
      obtain ⟨a,ea⟩ := lift_model hh hn (initial hu)
      exact (indicators hh (ea.2 _ hd)).2.2.1.symm.trans (low a ((ih ea).mpr hu))

theorem physical_depth (hh : 0 < h) (hn : 2 ≤ n) (j : ℕ) :
    (∃ b, physical h n j b) ↔ j < depth n h := by
  rw [← cutoff hh hn]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨v,hv⟩ := compress hn (physical_fits hb)
    exact ⟨v,(models hh hn hv j).mp hb⟩
  · rintro ⟨v,hv⟩
    obtain ⟨b,hb⟩ := lift_model hh hn (initial hv)
    exact ⟨b,(models hh hn hb j).mpr hv⟩

/-- On an actual finite support grid, a single global ceiling is
sufficient for unbounded depth if and only if it is at least 32. -/
theorem uniform (hh : 0 < h) :
    (∀ m : ℕ, 2 ≤ m → ∀ j : ℕ, (∃ b, physical h m j b) ↔ j < m) ↔ 32 ≤ 27+h := by
  constructor
  · intro a
    by_contra! g
    obtain ⟨N,e⟩ := sharp hh (by linarith)
    let m := N+2
    have hm : 2 ≤ m := by unfold m; omega
    obtain ⟨b,hb⟩ := (a m hm 0).mpr (by omega)
    obtain ⟨v,he⟩ := compress hm (physical_fits hb)
    exact e m (by unfold m; omega) ⟨v,(models hh hm he 0).mp hb⟩
  · intro g m hm k
    have t : threshold m < h := by
      have d : 0 < 5/(20*(m:ℝ)+1) := by positivity
      linarith only [g,d,threshold_formula m]
    rw [physical_depth hh hm,depth,if_neg (not_lt.mpr t.le),if_neg (ne_of_gt t)]

#print axioms physical_depth
#print axioms uniform
end
end Shorter.Capped
