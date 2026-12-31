import lower.ProjectionMarks

/-! Explicit support points for a one-date settlement law. -/
namespace Lower.Project
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ

def dot (a b d : ℝ) (x : Triple) : ℝ := a*x.1+b*x.2.1+d*x.2.2

def price (A B C D : ℝ) (u : Law) (w : Joint) : Triple :=
  let f := premium (nodes A B C D) D u.r w
  (f A, f B, f C)

/-- A compact set of representatives. Outside the finite grid the weights can be
chosen freely in their indicated intervals, with no effect on any premium. -/
def weights (G : Finset ℝ) (D : ℝ) (u : Law) : Set Joint :=
  Set.Icc (0 : Joint) (fun y _ => max (u.p y) 0) ∩
    {w | ∀ y ∈ G, (∑ s ∈ marks G D y, w y s) = u.p y}

theorem assigned_of_mem {G : Finset ℝ} {D : ℝ} {u : Law} {w : Joint}
    (hw : w ∈ weights G D u) : Assigned G D u w :=
  ⟨fun y _ s _ => hw.1.1 y s, hw.2⟩

theorem price_dot (A B C D a b d : ℝ) (u : Law) (w : Joint) :
    dot a b d (price A B C D u w) =
    (∑ y ∈ nodes A B C D, ∑ s ∈ marks (nodes A B C D) D y, w y s * h A B C a b d s) +
      u.r * (a+b+d) := by
  let G := nodes A B C D
  let f := fun k => ∑ y ∈ G, ∑ s ∈ marks G D y, w y s * c k s
  change a*(f A + u.r)+b*(f B + u.r)+d*(f C + u.r) = _
  calc
    _ = (a*f A+b*f B+d*f C)+u.r*(a+b+d) := by ring
    _ = _ := by
      apply congrArg (fun z => z + u.r*(a+b+d))
      simp only [f, G, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      unfold h
      ring

theorem price_le {A B C D : ℝ} (hB : A < B) (hC : B < C)
    {u : Law} {w : Joint} (hw : Assigned (nodes A B C D) D u w) (a b d : ℝ) :
    dot a b d (price A B C D u w) ≤
      eval (nodes A B C D) u (ψ A B C D a b d) (a+b+d) := by
  rw [price_dot]
  unfold eval
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro y hy
  rw [← hw.2 y hy, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  have hstrip := (Finset.mem_filter.mp hs).2
  exact mul_le_mul_of_nonneg_left (h_le_ψ hB hC hstrip.1 hstrip.2) (hw.1 y hy s hs)

/-- Every direction has a point attaining the sum of conditional maxima. -/
theorem price_attained {A B C D : ℝ} (hA : 0 ≤ A) (hB : A < B) (hC : B < C)
    (hD : 0 < D) {u : Law} (hu : Good (nodes A B C D) u) (a b d : ℝ) :
    ∃ w ∈ weights (nodes A B C D) D u, dot a b d (price A B C D u w) =
      eval (nodes A B C D) u (ψ A B C D a b d) (a+b+d) := by
  classical
  let G := nodes A B C D
  let k (y : ℝ) : ℝ := if hy : y ∈ G then
    Classical.choose (exists_ψ_mark hA hB hC hD hy a b d) else 0
  have hk (y : ℝ) (hy : y ∈ G) :
      k y ∈ marks G D y ∧ h A B C a b d (k y) = ψ A B C D a b d y := by
    unfold k
    rw [dif_pos hy]
    exact Classical.choose_spec (exists_ψ_mark hA hB hC hD hy a b d)
  let w : Joint := fun y s => if s = k y then max (u.p y) 0 else 0
  refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro y s
    change 0 ≤ w y s
    unfold w
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro y s
    change w y s ≤ max (u.p y) 0
    unfold w
    split
    · exact le_rfl
    · exact le_max_right _ _
  · intro y hy
    simp [w, (hk y hy).1, max_eq_left (hu.1 y hy), G]
  · rw [price_dot]
    unfold eval
    apply congrArg (fun z => z + u.r*(a+b+d))
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_eq_single_of_mem (k y) (hk y hy).1]
    · simp [w, (hk y hy).2, max_eq_left (hu.1 y hy)]
    · intro s _ hne
      simp [w, hne]

end
end Lower.Project
