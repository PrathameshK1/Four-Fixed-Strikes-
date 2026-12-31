import lower.FirstSpread

/-! The lower anchor. The fixed price at J makes every smaller positive
premium variable. Thus the final move may collapse ground mass and the
first diagonal cell to their barycenter (g,g). -/
namespace Lower.Frame
noncomputable section
variable {F : Frame} {S : Row → Prop}

namespace FirstGap

private lemma collapse {J L : ℝ} (q : F.FirstGap S J L) : False := by
  have fixedJ := q.fixed_at_first
  have g := F.pure F.gInfo.1
  have j := F.pure q.jmem
  have z := F.pure F.zero
  let d := J • atom F.g F.g - (J-F.g) • atom 0 0 - F.g • atom J J
  have high (k : ℝ) (jk : J ≤ k) :
      J*c k F.g - (J-F.g)*c k 0 - F.g*c k J = 0 := by
    rw [below (q.gj.le.trans jk), below (q.jpos.le.trans jk), below jk]
    ring
  have step : F.Step S d := by
    constructor
    · intro y t _ no
      simp only [d, map_sub, map_smul, smul_eq_mul, cell_erase q.diagonal no,
        cell_erase q.ground no, mul_zero, sub_zero]
      exact mul_nonneg q.jpos.le (cell_nonneg ..)
    · simp only [d, map_sub, map_smul, smul_eq_mul, F.tot_atom g, F.tot_atom z, F.tot_atom j]
      ring
    · exact fun fixed => (q.varies fixed).elim
    · intro _
      simp [d]
    · intro k hk fixed
      simp only [d, map_sub, map_smul, smul_eq_mul, F.x_atom g, F.x_atom z, F.x_atom j]
      rcases q.outside hk fixed with rfl | jk
      · rw [above F.gInfo.2.le, below le_rfl, above q.jpos.le]
        ring
      · exact high k jk.le
    · intro k hk _ fixed
      simp only [d, map_sub, map_smul, smul_eq_mul, F.p_atom g, F.p_atom z, F.p_atom j]
      exact high k (le_of_not_gt fun kj => q.no_lower_quote fixedJ (F.limits hk).1 kj fixed)
  apply q.forbid F.gInfo.2 q.gj step g
  simpa [d, F.gInfo.2.ne', q.gj.ne] using q.jpos

end FirstGap

/-- Whenever the first positive shadow node is absent throughout a flexible
slice, the mass at zero is constant on the slice. -/
theorem lower_fixed (h : F.Flex S) (absent : ∀ u, S u → F.mass F.g u = 0) :
    Fixed S (F.mass 0) := by
  by_contra varies
  obtain ⟨J, L, q⟩ := FirstGap.choose h absent varies
  exact q.collapse

end
end Lower.Frame
