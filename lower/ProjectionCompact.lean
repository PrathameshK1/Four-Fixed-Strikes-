import lower.ProjectionSupport
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Convexity and compactness of the set of attainable three-call premia. -/
namespace Lower.Project
noncomputable section

theorem compact_weights (G : Finset ℝ) (D : ℝ) (u : Law) :
    IsCompact (weights G D u) := by
  have cls : IsClosed {w : Joint | ∀ y ∈ G, (∑ s ∈ marks G D y, w y s) = u.p y} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter (fun y => isClosed_iInter (fun _ => ?_))
    apply isClosed_eq _ continuous_const
    apply continuous_finset_sum
    intro s _
    exact (continuous_apply s).comp (continuous_apply y)
  exact isCompact_Icc.inter_right cls

theorem convex_weights (G : Finset ℝ) (D : ℝ) (u : Law) :
    Convex ℝ (weights G D u) := by
  intro v hv w hw a b ha hb hab
  have hc : Convex ℝ (Set.Icc (0 : Joint) (fun y _ => max (u.p y) 0)) :=
    convex_Icc _ _
  refine ⟨hc hv.1 hw.1 ha hb hab, ?_⟩
  intro y hy
  have hv' : (∑ s ∈ marks G D y, v y s) = u.p y := hv.2 y hy
  have hw' : (∑ s ∈ marks G D y, w y s) = u.p y := hw.2 y hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hv', hw', ← add_mul, hab, one_mul]

theorem continuous_premium (G : Finset ℝ) (D r k : ℝ) :
    Continuous (fun w : Joint => premium G D r w k) := by
  unfold premium
  apply Continuous.add _ continuous_const
  apply continuous_finset_sum
  intro y _
  apply continuous_finset_sum
  intro s _
  apply Continuous.mul _ continuous_const
  exact (continuous_apply s).comp (continuous_apply y)

theorem premium_combo (G : Finset ℝ) (D r k : ℝ) (v w : Joint)
    {a b : ℝ} (hab : a + b = 1) :
    premium G D r (a • v + b • w) k = a * premium G D r v k + b * premium G D r w k := by
  have ht : a*r+b*r = r := by rw [← add_mul, hab, one_mul]
  unfold premium
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [ht]

def attainable (A B C D : ℝ) (u : Law) : Set Triple :=
  price A B C D u '' weights (nodes A B C D) D u

theorem compact_attainable (A B C D : ℝ) (u : Law) :
    IsCompact (attainable A B C D u) := by
  let G := nodes A B C D
  apply (compact_weights G D u).image
  exact (continuous_premium G D u.r A).prodMk
    ((continuous_premium G D u.r B).prodMk (continuous_premium G D u.r C))

theorem convex_attainable (A B C D : ℝ) (u : Law) :
    Convex ℝ (attainable A B C D u) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  let G := nodes A B C D
  refine ⟨a • v + b • w, convex_weights G D u hv hw ha hb hab, ?_⟩
  exact Prod.ext (premium_combo G D u.r A v w hab)
    (Prod.ext (premium_combo G D u.r B v w hab) (premium_combo G D u.r C v w hab))

end
end Lower.Project
