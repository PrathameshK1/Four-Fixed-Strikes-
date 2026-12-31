import lower.FirstGap

/-!
The first occupied positive shadow must carry its own mark. We can then
exclude lower marks at every positive shadow by a swap. This determines
all settlement vertical spreads below J.
-/
namespace Lower.Frame.FirstGap
noncomputable section
variable {F : Frame} {S : Row → Prop} {J L : ℝ}
variable (q : F.FirstGap S J L)
include q

/-- Set a = min s L. When s ≤ L we keep the mark and move directly to L.
Otherwise the two diagonal cells at L and J interpolate the old mark s. -/
private lemma interpolate {s k : ℝ} (le : s ≤ J) (hk : k ∈ F.G) :
    (J-s)*c k (min s L) + (s-min s L)*c k J = (J-min s L)*c k s := by
  rcases le_total s L with sl | ls
  · rw [min_eq_left sl]
    ring
  rw [min_eq_right ls]
  rcases q.adjacent k hk with kl | jk
  · rw [above kl, above (kl.trans q.lj.le), above (kl.trans ls)]
    ring
  · rw [below (q.lj.le.trans jk), below jk, below (le.trans jk)]
    ring

/-- Lowering the shadow releases first moment, used to move ground mass
to (g,0). Every settlement call and every fixed shadow price is preserved. -/
lemma pure_mark {s : ℝ} (occ : F.Occurs S J s) : s = J := by
  obtain ⟨_, marks, ⟨js, sp⟩, sj⟩ := F.valid_iff.mp occ.1
  refine le_antisymm sj ?_
  by_contra! lt
  let a := min s L
  have valid : F.Valid L a := by
    rcases le_total s L with le | le
    · rw [show a = s from min_eq_left le]
      exact F.valid_iff.mpr ⟨q.lmem, marks, ⟨by linarith only [q.lj, js], sp⟩, le⟩
    · rw [show a = L from min_eq_right le]
      exact F.pure q.lmem
  have Jvalid := F.pure q.jmem
  have extra : 0 ≤ s-a := sub_nonneg.mpr (min_le_left ..)
  have amount := mul_pos F.gInfo.2 (sub_pos.mpr lt)
  have gain := mul_pos (sub_pos.mpr lt) (sub_pos.mpr q.lj)
  let d := (F.g*(J-s)) • atom L a + (F.g*(s-a)) • atom J J +
    ((J-s)*(J-L)) • atom F.g 0 - (F.g*(J-a)) • atom J s -
    ((J-s)*(J-L)) • atom 0 0
  have step : F.Step S d := by
    constructor
    · intro y t _ no
      simp only [d, map_add, map_sub, map_smul, smul_eq_mul, cell_erase occ no,
        cell_erase q.ground no, mul_zero, sub_zero]
      exact add_nonneg (add_nonneg (mul_nonneg amount.le (cell_nonneg ..))
        (mul_nonneg (mul_nonneg F.gInfo.2.le extra) (cell_nonneg ..)))
        (mul_nonneg gain.le (cell_nonneg ..))
    · simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.tot_atom valid, F.tot_atom Jvalid,
        F.tot_atom F.low, F.tot_atom occ.1, F.tot_atom q.ground.1]
      ring
    · exact fun fixed => (q.varies fixed).elim
    · intro _
      simp [d]
    · intro k hk fixed
      simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.x_atom valid, F.x_atom Jvalid,
        F.x_atom F.low, F.x_atom occ.1, F.x_atom q.ground.1]
      rcases q.outside hk fixed with rfl | jk
      · rw [above q.lpos.le, above q.jpos.le, above F.gInfo.2.le, below le_rfl]
        ring
      · rw [below (q.lj.trans jk).le, below jk.le, below (q.gj.trans jk).le,
          below (q.jpos.trans jk).le]
        ring
    · intro k hk _ _
      simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.p_atom valid, F.p_atom Jvalid,
        F.p_atom F.low, F.p_atom occ.1, F.p_atom q.ground.1]
      have eq : (J-s)*c k a + (s-a)*c k J = (J-a)*c k s := q.interpolate sj hk
      rw [mul_assoc, mul_assoc F.g (s-a), ← mul_add, eq]
      ring
  apply q.forbid q.lpos q.lj step valid
  simp only [d, map_add, map_sub, map_smul, smul_eq_mul, cell_atom, if_pos rfl, if_true,
    if_neg q.lj.ne, if_neg q.lpos.ne', mul_one, mul_zero, add_zero, sub_zero]
  exact add_pos_of_pos_of_nonneg amount (mul_nonneg gain.le (cell_nonneg L a F.g 0))

lemma diagonal : F.Occurs S J J := by
  obtain ⟨s, hs⟩ := q.seen
  rwa [q.pure_mark hs] at hs

lemma high_mark {y s : ℝ} (pos : 0 < y) (occ : F.Occurs S y s) : J ≤ s := by
  by_contra! lt
  have jy := q.least y pos ⟨s, occ⟩
  obtain ⟨hy, marks, ⟨ys, sp⟩, _⟩ := F.valid_iff.mp occ.1
  have js : F.Valid J s := F.valid_iff.mpr
    ⟨q.jmem, marks, ⟨by linarith only [jy, ys], sp⟩, lt.le⟩
  have yj : F.Valid y J := F.valid_iff.mpr
    ⟨hy, Or.inl q.jmem, ⟨ys.trans lt.le, q.jpos.le⟩, jy⟩
  exact lt.ne (q.pure_mark (q.flex.swap q.diagonal occ js yj))

lemma quote_formula {u : Row} (hu : S u) {k : ℝ} (kp : 0 ≤ k) (kj : k ≤ J) :
    F.P k u = F.P J u + (1-F.mass 0 u) * (J-k) := by
  have eq (y : ℝ) (hy : y ∈ F.G) :
      (∑ s ∈ F.M y, cell y s u * c k s) =
      (∑ s ∈ F.M y, cell y s u * c J s) + F.mass y u * (J-k) -
        (if y = 0 then F.mass 0 u * (J-k) else 0) := by
    by_cases yz : y = 0
    · subst y
      rw [if_pos rfl, add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro s hs
      have le := (F.valid_iff.mp (show F.Valid 0 s from ⟨hy, hs⟩)).2.2.2
      rw [below (le.trans kp), below (le.trans q.jpos.le)]
    rw [if_neg yz, sub_zero, F.m_eval, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases occ : F.Occurs S y s
    · have le := q.high_mark (lt_of_le_of_ne (F.limits hy).1 (Ne.symm yz)) occ
      rw [above (kj.trans le), above le]
      ring
    · simp [q.flex.blank hu ⟨hy, hs⟩ occ]
  rw [F.p_eval, F.p_eval, Finset.sum_congr rfl eq, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← F.tot_eval, (q.flex.ok _ hu).2.1]
  simp only [Finset.sum_ite_eq', if_pos F.zero]
  ring

/-- When the price at J is fixed, every lower grid premium varies. -/
lemma no_lower_quote (fixedJ : Fixed S (F.P J)) {k : ℝ} (kp : 0 ≤ k) (kj : k < J) :
    ¬ Fixed S (F.P k) := by
  intro fixed
  apply q.varies
  intro u v hu hv
  have eq := fixed u v hu hv
  rw [q.quote_formula hu kp kj.le, q.quote_formula hv kp kj.le, fixedJ u v hu hv] at eq
  have sub := mul_right_cancel₀ (sub_pos.mpr kj).ne' (add_left_cancel eq)
  linarith only [sub]

end
end Lower.Frame.FirstGap
