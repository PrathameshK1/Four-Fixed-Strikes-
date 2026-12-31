import lower.Rows

/-! Interpolate an arbitrary settlement mark with the two neighboring
grid marks, keeping the shadow and all strikes on the frame fixed. -/
namespace Lower.Frame
noncomputable section
variable (F : Frame)

theorem split_settlement {y s : ℝ} (hy : y ∈ F.G) (hs : c F.D y ≤ s) (ht : s ≤ y) :
    ∃ l ∈ F.M y, ∃ u ∈ F.M y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s = (1-t)*l+t*u ∧
      ∀ k ∈ F.G, c k s = (1-t)*c k l + t*c k u := by
  let L := (F.M y).filter (· ≤ s)
  let U := (F.M y).filter (s ≤ ·)
  have low : c F.D y ∈ F.M y := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨y,hy,rfl⟩)),le_rfl,hs.trans ht⟩
  have hl : L.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨low,hs⟩⟩
  have hu : U.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨(F.pure hy).2,ht⟩⟩
  let l := L.max' hl
  let u := U.min' hu
  obtain ⟨lm,ls⟩ := Finset.mem_filter.mp (show l ∈ L from Finset.max'_mem _ _)
  obtain ⟨um,su⟩ := Finset.mem_filter.mp (show u ∈ U from Finset.min'_mem _ _)
  have gap (k : ℝ) (hk : k ∈ F.G) : k ≤ l ∨ u ≤ k := by
    by_contra! h
    have h1 := (Finset.mem_filter.mp lm).2.1
    have h2 := (Finset.mem_filter.mp um).2.2
    have km : k ∈ F.M y := Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inl hk),h1.trans h.1.le,h.2.le.trans h2⟩
    rcases le_total k s with h3|h3
    · exact (not_le.mpr h.1) (Finset.le_max' L k (Finset.mem_filter.mpr ⟨km,h3⟩))
    · exact (not_le.mpr h.2) (Finset.min'_le U k (Finset.mem_filter.mpr ⟨km,h3⟩))
  refine ⟨l,lm,u,um,?_⟩
  rcases (ls.trans su).eq_or_lt with eq|lt
  · have e : s=l := le_antisymm (su.trans eq.ge) ls
    exact ⟨0,le_rfl,zero_le_one,by simp [e],fun k _ => by simp [e]⟩
  let t := (s-l)/(u-l)
  have hp : 0 < u-l := sub_pos.mpr lt
  have he : s = (1-t)*l+t*u := by
    have hz : t*(u-l) = s-l := div_mul_cancel₀ _ hp.ne'
    linarith
  refine ⟨t,div_nonneg (sub_nonneg.mpr ls) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right su _),he,?_⟩
  intro k hk
  unfold c
  rcases gap k hk with h|h
  · rw [max_eq_left (sub_nonneg.mpr (h.trans ls)),max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (h.trans lt.le))]
    linarith
  · rw [max_eq_right (sub_nonpos.mpr (su.trans h)),
        max_eq_right (sub_nonpos.mpr (lt.le.trans h)),max_eq_right (sub_nonpos.mpr h)]
    ring

#print axioms split_settlement
end
end Lower.Frame
