import lower.StripPair

/-! A common endpoint switch splits the two mixed cases with negative
first coefficient and nonnegative last coefficient into pairs. -/
namespace Lower.Strip
noncomputable section

variable {A B C D y s a b d K J t p q : ℝ}

theorem cross_tie (P : Setup A B C D) (ha : a ≤ 0) (ht : 0 ≤ a+b+d) :
    ∃ t, A < t ∧ (-a)*span D A t = b*span D B t + d*span D C t := by
  have hb := P.ha.trans P.hb.le
  have hc := hb.trans P.hc.le
  have hf (y : ℝ) :
      h A B C a b d y - h A B C a b d (c D y) =
        a*span D A y + b*span D B y + d*span D C y := by
    rw [span_shift P.ha,span_shift hb,span_shift hc]
    unfold h
    ring
  have hl : h A B C a b d B ≤ h A B C a b d (c D B) := by
    apply sub_nonpos.mp
    rw [hf,span_zero P.hd.le (le_refl B),span_zero P.hd.le P.hc.le]
    simpa using mul_nonpos_of_nonpos_of_nonneg ha (span_nonneg P.hd.le A B)
  have hr : h A B C a b d (c D (C+D)) ≤ h A B C a b d (C+D) := by
    apply sub_nonneg.mp
    rw [hf,span_flat P.hd.le (add_le_add_right (P.hb.le.trans P.hc.le) D),
      span_flat P.hd.le (add_le_add_right P.hc.le D),span_flat P.hd.le (le_refl (C+D))]
    linarith only [mul_nonneg ht P.hd.le]
  obtain ⟨t,htl,_,he⟩ := exists_switch (by linarith [P.hc,P.hd] : B ≤ C+D) hl hr
  exact ⟨t,P.hb.trans_le htl,by linarith only [hf t,he]⟩

/-- One ask against two bids. -/
theorem cross_positive (P : Setup A B C D) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (ht : 0 ≤ a+b+d) : Pass P a b d := by
  obtain ⟨t,hat,he⟩ := cross_tie P ha ht
  have hst := span_pos P.hd hat
  let u := b*span D B t / span D A t
  let v := d*span D C t / span D A t
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hb (span_nonneg P.hd.le _ _)) hst.le
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hd (span_nonneg P.hd.le _ _)) hst.le
  have hub : u ≤ b :=
    (div_le_iff₀ hst).mpr (mul_le_mul_of_nonneg_left (span_rev P.hb.le P.hd.le t) hb)
  have hvd : v ≤ d :=
    (div_le_iff₀ hst).mpr (mul_le_mul_of_nonneg_left
      (span_rev (P.hb.le.trans P.hc.le) P.hd.le t) hd)
  have hue : u*span D A t = b*span D B t := div_mul_cancel₀ _ hst.ne'
  have hve : v*span D A t = d*span D C t := div_mul_cancel₀ _ hst.ne'
  have huva : -u + -v = a := by
    apply mul_right_cancel₀ hst.ne'
    linarith only [he,hue,hve]
  have fu (x : ℝ) : h A B C (-u) b 0 x = -u*c A x+b*c B x := by simp [h]
  have fv (x : ℝ) : h A B C (-v) 0 d x = -v*c A x+d*c C x := by simp [h]
  have hac := P.hb.le.trans P.hc.le
  have p₁ := pass_pair P P.ha P.hb.le u_grid hu hub (by ring) fu
  have p₂ := pass_pair P P.ha hac u_grid hv hvd (by ring) fv
  have s₁ := pair_switch P P.ha P.hb.le hu hub fu hat hue
  have s₂ := pair_switch P P.ha hac hv hvd fv hat hve
  have add := add_switch p₁ p₂ (Or.inr ⟨neg_nonpos.mpr hu,neg_nonpos.mpr hv⟩)
    (agree_zero b) (zero_agree d) s₁ s₂ le_rfl (fun y _ => le_total y t)
  rwa [huva,add_zero,zero_add] at add

/-- Two asks against one bid. -/
theorem cross_negative (P : Setup A B C D) (ha : a < 0) (hb : b ≤ 0)
    (ht : 0 ≤ a+b+d) : Pass P a b d := by
  obtain ⟨t,hat,he⟩ := cross_tie P ha.le ht
  have hst := span_pos P.hd hat
  have hct : C < t := by
    by_contra! hx
    rw [span_zero P.hd.le hx] at he
    have hn := mul_nonpos_of_nonpos_of_nonneg hb (span_nonneg P.hd.le B t)
    linarith only [he,hn,mul_pos (neg_pos.mpr ha) hst]
  have hsc := span_pos P.hd hct
  let u := (-a)*span D A t / span D C t
  let v := (-b)*span D B t / span D C t
  have ha₀ := neg_nonneg.mpr ha.le
  have hb₀ := neg_nonneg.mpr hb
  have hac := P.hb.le.trans P.hc.le
  have hua : -a ≤ u :=
    (le_div_iff₀ hsc).mpr (mul_le_mul_of_nonneg_left (span_rev hac P.hd.le t) ha₀)
  have hvb : -b ≤ v :=
    (le_div_iff₀ hsc).mpr (mul_le_mul_of_nonneg_left (span_rev P.hc.le P.hd.le t) hb₀)
  have hue : (-a)*span D A t = u*span D C t := (div_mul_cancel₀ _ hsc.ne').symm
  have hve : (-b)*span D B t = v*span D C t := (div_mul_cancel₀ _ hsc.ne').symm
  have huvd : u+v = d := by
    apply mul_right_cancel₀ hsc.ne'
    linarith only [he,hue,hve]
  have fu (x : ℝ) : h A B C a 0 u x = -(-a)*c A x+u*c C x := by simp [h]
  have fv (x : ℝ) : h A B C 0 b v x = -(-b)*c B x+v*c C x := by simp [h]
  have hB := P.ha.trans P.hb.le
  have p₁ := pass_pair P P.ha hac u_grid ha₀ hua (by ring) fu
  have p₂ := pass_pair P hB P.hc.le v_grid hb₀ hvb (by ring) fv
  have s₁ := pair_switch P P.ha hac ha₀ hua fu hat hue
  have s₂ := pair_switch P hB P.hc.le hb₀ hvb fv (P.hc.trans hct) hve
  have add := add_switch p₁ p₂ (agree_zero a) (zero_agree b)
    (Or.inl ⟨ha₀.trans hua,hb₀.trans hvb⟩) s₁ s₂ le_rfl (fun y _ => le_total y t)
  rwa [huvd,add_zero,zero_add] at add

theorem pass_nonneg_last (P : Setup A B C D) (hd : 0 ≤ d) : Pass P a b d := by
  rcases le_or_gt 0 a with ha|ha
  · rcases le_or_gt 0 (a+b) with hb|hb
    · exact pass_inc₂ P ha hb hd
    have hp : Pass P 0 (a+b) d := by
      rcases le_total (a+b+d) 0 with ht|ht
      · exact pass_dec₂ P hb.le hd ht
      · apply pass_pair P (P.ha.trans P.hb.le) P.hc.le v_grid (neg_nonneg.mpr hb.le)
          (show -(a+b) ≤ d by linarith) (by ring)
        intro x
        simp [h]
    simpa using peel_first ha hb.le hp
  · rcases le_total (a+b+d) 0 with ht|ht
    · exact pass_dec P ha.le hd ht
    · rcases le_total 0 b with hb|hb
      · exact cross_positive P ha.le hb hd ht
      · exact cross_negative P ha hb ht

end
end Lower.Strip
