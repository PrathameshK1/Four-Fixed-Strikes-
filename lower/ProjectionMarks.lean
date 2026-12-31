import lower.Laws

/-! The maximum of a signed three-call payoff on one closed settlement strip. -/
namespace Lower
noncomputable section

private theorem affine_middle_le {f : ℝ → ℝ} {l x u m a b : ℝ}
    (hl : l ≤ x) (hu : x ≤ u)
    (hf : ∀ z, l ≤ z → z ≤ u → f z = a*z+b)
    (h₁ : f l ≤ m) (h₂ : f u ≤ m) : f x ≤ m := by
  rw [hf x hl hu]
  rcases le_total 0 a with ha | ha
  · rw [hf u (hl.trans hu) le_rfl] at h₂
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hu ha) b).trans h₂
  · rw [hf l le_rfl (hl.trans hu)] at h₁
    exact (add_le_add_right (mul_le_mul_of_nonpos_left hl ha) b).trans h₁

private theorem clip_left {D y k s : ℝ} (hl : c D y ≤ s) (hu : s ≤ y) (hk : k ≤ s) :
    k ≤ clip D y k ∧ clip D y k ≤ s :=
  ⟨le_min (hk.trans hu) (le_max_right _ _), min_le_of_right_le (max_le hl hk)⟩

private theorem clip_right {D y k s : ℝ} (hl : c D y ≤ s) (hu : s ≤ y) (hk : s ≤ k) :
    s ≤ clip D y k ∧ clip D y k ≤ k :=
  ⟨le_min hu (le_max_of_le_right hk), min_le_of_right_le (max_le (hl.trans hk) le_rfl)⟩

/-- The clipped endpoints dominate every mark, including any extra grid marks. -/
theorem h_le_ψ {A B C D a b d y s : ℝ} (hB : A < B) (hC : B < C)
    (hs : c D y ≤ s) (hsy : s ≤ y) :
    h A B C a b d s ≤ ψ A B C D a b d y := by
  have hL : h A B C a b d (c D y) ≤ ψ A B C D a b d y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hU : h A B C a b d y ≤ ψ A B C D a b d y :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : h A B C a b d (clip D y A) ≤ ψ A B C D a b d y :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : h A B C a b d (clip D y B) ≤ ψ A B C D a b d y :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : h A B C a b d (clip D y C) ≤ ψ A B C D a b d y :=
    (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total s A with hA | hA
  · have hz : ∀ x, x ≤ A → h A B C a b d x = 0 := by
      intro x hx
      simp [h, c, max_eq_right (sub_nonpos.mpr hx),
        max_eq_right (sub_nonpos.mpr (hx.trans hB.le)),
        max_eq_right (sub_nonpos.mpr ((hx.trans hB.le).trans hC.le))]
    rw [hz s hA, ← hz (c D y) (hs.trans hA)]
    exact hL
  obtain ⟨ha₁,ha₂⟩ := clip_left hs hsy hA
  rcases le_total s B with hb | hb
  · obtain ⟨hb₁,hb₂⟩ := clip_right hs hsy hb
    refine affine_middle_le (a:=a) (b:=-a*A) ha₂ hb₁ ?_ h₁ h₂
    intro z hlu huv
    unfold h c
    rw [max_eq_left (sub_nonneg.mpr (ha₁.trans hlu)),
      max_eq_right (sub_nonpos.mpr (huv.trans hb₂)),
      max_eq_right (sub_nonpos.mpr ((huv.trans hb₂).trans hC.le))]
    ring
  obtain ⟨hb₁,hb₂⟩ := clip_left hs hsy hb
  rcases le_total s C with hc | hc
  · obtain ⟨hc₁,hc₂⟩ := clip_right hs hsy hc
    refine affine_middle_le (a:=a+b) (b:=-a*A-b*B) hb₂ hc₁ ?_ h₂ h₃
    intro z hlu huv
    unfold h c
    rw [max_eq_left (sub_nonneg.mpr (hB.le.trans (hb₁.trans hlu))),
      max_eq_left (sub_nonneg.mpr (hb₁.trans hlu)),
      max_eq_right (sub_nonpos.mpr (huv.trans hc₂))]
    ring
  obtain ⟨hc₁,hc₂⟩ := clip_left hs hsy hc
  refine affine_middle_le (a:=a+b+d) (b:=-a*A-b*B-d*C) hc₂ hsy ?_ h₃ hU
  intro z hlu _
  unfold h c
  rw [max_eq_left (sub_nonneg.mpr ((hB.le.trans hC.le).trans (hc₁.trans hlu))),
    max_eq_left (sub_nonneg.mpr (hC.le.trans (hc₁.trans hlu))),
    max_eq_left (sub_nonneg.mpr (hc₁.trans hlu))]
  ring

private theorem max_attained {S : Finset ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (ha : ∃ s ∈ S, f s = a) (hb : ∃ s ∈ S, f s = b) :
    ∃ s ∈ S, f s = max a b := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem exists_ψ_mark {A B C D y : ℝ} (hA : 0 ≤ A) (hB : A < B)
    (hC : B < C) (hD : 0 < D) (hy : y ∈ nodes A B C D) (a b d : ℝ) :
    ∃ s ∈ marks (nodes A B C D) D y, h A B C a b d s = ψ A B C D a b d y := by
  let G := nodes A B C D
  have hy0 : 0 ≤ y := by
    have hg := in_nodes.mp hy
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hlo : c D y ≤ y := max_le (sub_le_self _ hD.le) hy0
  have hy' : y ∈ G ∪ G.image (c D) := Finset.mem_union_left _ hy
  have hlow : c D y ∈ G ∪ G.image (c D) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (c D) hy)
  have hclip : ∀ k ∈ G, clip D y k ∈ marks G D y := by
    intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨?_, le_min hlo (le_max_left _ _), min_le_left _ _⟩
    unfold clip
    rcases le_total y (max (c D y) k) with h | h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    rcases le_total (c D y) k with h' | h'
    · rw [max_eq_right h']
      exact Finset.mem_union_left _ hk
    · rwa [max_eq_left h']
  unfold ψ
  refine max_attained (max_attained ?_ ?_) (max_attained (max_attained ?_ ?_) ?_)
  · exact ⟨c D y, Finset.mem_filter.mpr ⟨hlow, le_rfl, hlo⟩, rfl⟩
  · exact ⟨y, Finset.mem_filter.mpr ⟨hy', hlo, le_rfl⟩, rfl⟩
  · exact ⟨_, hclip A (by simp [G, nodes]), rfl⟩
  · exact ⟨_, hclip B (by simp [G, nodes]), rfl⟩
  · exact ⟨_, hclip C (by simp [G, nodes]), rfl⟩

end
end Lower
