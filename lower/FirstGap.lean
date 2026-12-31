import lower.Local

/-! The gap immediately below the first positive shadow attained anywhere
on a flexible slice. Throughout these lemmas we assume that the zero mass
varies. This is the contradiction hypothesis of the lower-anchor proof. -/
namespace Lower.Frame
noncomputable section

/-- J is the first occupied positive shadow and L its grid predecessor.
The missing anchor g guarantees that L is positive. -/
structure FirstGap (F : Frame) (S : Row → Prop) (J L : ℝ) : Prop where
  flex : F.Flex S
  varies : ¬ Fixed S (F.mass 0)
  ground : F.Occurs S 0 0
  seen : F.Seen S J
  jmem : J ∈ F.G
  lmem : L ∈ F.G
  gl : F.g ≤ L
  lj : L < J
  least : ∀ y, 0 < y → F.Seen S y → J ≤ y
  adjacent : ∀ k ∈ F.G, k ≤ L ∨ J ≤ k

namespace FirstGap
variable {F : Frame} {S : Row → Prop} {J L : ℝ}

lemma choose (h : F.Flex S) (absent : ∀ u, S u → F.mass F.g u = 0)
    (varies : ¬ Fixed S (F.mass 0)) : ∃ J L, F.FirstGap S J L := by
  classical
  have ground : F.Occurs S 0 0 := by
    have seen : F.Seen S 0 := by
      by_contra no
      exact varies fun _ _ hu hv =>
        (h.missing hu F.zero no).trans (h.missing hv F.zero no).symm
    obtain ⟨s, hs⟩ := seen
    obtain ⟨_, _, ⟨_, pos⟩, neg⟩ := F.valid_iff.mp hs.1
    rwa [le_antisymm neg pos] at hs
  let T := F.G.filter (fun y => 0 < y ∧ F.Seen S y)
  have nonempty : T.Nonempty := by
    by_contra no
    have one (u : Row) (hu : S u) : F.mass 0 u = 1 := by
      have eq := (h.ok u hu).2.1
      rw [F.tot_eval, Finset.sum_eq_single_of_mem 0 F.zero] at eq
      · exact eq
      · intro y hy ne
        have pos := lt_of_le_of_ne (F.limits hy).1 ne.symm
        exact h.missing hu hy fun seen => no ⟨y, Finset.mem_filter.mpr ⟨hy, pos, seen⟩⟩
    exact varies fun u v hu hv => (one u hu).trans (one v hv).symm
  let J := T.min' nonempty
  have jm : J ∈ F.G ∧ 0 < J ∧ F.Seen S J := Finset.mem_filter.mp (Finset.min'_mem T nonempty)
  have gj : F.g < J := by
    refine lt_of_le_of_ne (F.first jm.1 jm.2.1) ?_
    intro eq
    obtain ⟨u, hu, pos⟩ := (h.seen_iff jm.1).mp jm.2.2
    rw [← eq, absent u hu] at pos
    exact lt_irrefl _ pos
  let T' := F.G.filter (· < J)
  have ne : T'.Nonempty := ⟨F.g, Finset.mem_filter.mpr ⟨F.gInfo.1, gj⟩⟩
  let L := T'.max' ne
  have lm : L ∈ F.G ∧ L < J := Finset.mem_filter.mp (Finset.max'_mem T' ne)
  have gl : F.g ≤ L := Finset.le_max' T' _ (Finset.mem_filter.mpr ⟨F.gInfo.1, gj⟩)
  refine ⟨J, L, h, varies, ground, jm.2.2, jm.1, lm.1, gl, lm.2, ?_, ?_⟩
  · rintro y pos ⟨s, hs⟩
    exact Finset.min'_le T y (Finset.mem_filter.mpr ⟨hs.1.1, pos, s, hs⟩)
  · intro k hk
    rcases lt_or_ge k J with lt | ge
    · exact Or.inl (Finset.le_max' T' k (Finset.mem_filter.mpr ⟨hk, lt⟩))
    · exact Or.inr ge

lemma below {k y : ℝ} (le : y ≤ k) : c k y = 0 :=
  max_eq_right (sub_nonpos.mpr le)

lemma above {k y : ℝ} (le : k ≤ y) : c k y = y - k :=
  max_eq_left (sub_nonneg.mpr le)

variable (q : F.FirstGap S J L)
include q

lemma lpos : 0 < L := F.gInfo.2.trans_le q.gl
lemma jpos : 0 < J := q.lpos.trans q.lj
lemma gj : F.g < J := q.gl.trans_lt q.lj

/-- At every positive strike up to and including J the shadow price
determines the zero mass because the mean is fixed. -/
lemma varying {k : ℝ} (pos : 0 < k) (kj : k ≤ J) : ¬ Fixed S (F.Xc k) := by
  have formula (u : Row) (hu : S u) :
      F.Xc k u = F.Xc 0 u - k + F.mass 0 u * k := by
    apply F.low_formula (q.flex.ok u hu) pos.le
    intro y hy yp lt
    exact q.flex.missing hu hy fun seen => (not_le.mpr (lt.trans_le kj)) (q.least y yp seen)
  intro fixed
  apply q.varies
  intro u v hu hv
  have eq := fixed u v hu hv
  rw [formula u hu, formula v hv, q.flex.mean u v hu hv] at eq
  exact mul_right_cancel₀ pos.ne' (add_left_cancel eq)

lemma outside {k : ℝ} (hk : k ∈ F.G) (fixed : Fixed S (F.Xc k)) : k = 0 ∨ J < k := by
  rcases (F.limits hk).1.eq_or_lt with eq | pos
  · exact Or.inl eq.symm
  · exact Or.inr (lt_of_not_ge fun kj => q.varying pos kj fixed)

/-- A feasible direction cannot add any cell at a positive shadow below J. -/
lemma forbid {d : Row} {y s : ℝ} (pos : 0 < y) (lt : y < J) (step : F.Step S d)
    (valid : F.Valid y s) (gain : 0 < cell y s d) : False :=
  (not_le.mpr lt) (q.least y pos ⟨s, q.flex.creates step valid gain⟩)

end FirstGap
end
end Lower.Frame
