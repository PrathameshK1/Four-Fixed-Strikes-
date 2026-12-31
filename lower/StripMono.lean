import lower.StripBase

/-! Monotone comparisons and the two compatible flat-tail splits. -/
namespace Lower.Strip
noncomputable section

variable {A B C D y s a b d K J : ℝ}

theorem increasing (P : Setup A B C D) (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hd : 0 ≤ a+b+d)
    (x z : ℝ) (hx : x ≤ z) : h A B C a b d x ≤ h A B C a b d z := by
  unfold h
  linarith only [mul_le_mul_of_nonneg_left (c_vertical P.hb.le hx) ha,
    mul_le_mul_of_nonneg_left (c_vertical P.hc.le hx) hb,
    mul_le_mul_of_nonneg_left (c_mono C hx) hd]

theorem decreasing (P : Setup A B C D) (ha : a ≤ 0) (hb : a+b ≤ 0) (hd : a+b+d ≤ 0)
    (x z : ℝ) (hx : x ≤ z) : h A B C a b d z ≤ h A B C a b d x := by
  unfold h
  linarith only [mul_le_mul_of_nonpos_left (c_vertical P.hb.le hx) ha,
    mul_le_mul_of_nonpos_left (c_vertical P.hc.le hx) hb,
    mul_le_mul_of_nonpos_left (c_mono C hx) hd]

theorem upper (P : Setup A B C D) (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hd : 0 ≤ a+b+d)
    (y : ℝ) (hy : Grid A B C D y) :
    ψ A B C D a b d y = h A B C a b d y :=
  ψ_upper (c_le P.hd.le (gy P hy)) (increasing P ha hb hd)

theorem lower (P : Setup A B C D) (ha : a ≤ 0) (hb : a+b ≤ 0) (hd : a+b+d ≤ 0)
    (y : ℝ) (hy : Grid A B C D y) :
    ψ A B C D a b d y = h A B C a b d (c D y) :=
  ψ_lower (c_le P.hd.le (gy P hy)) (decreasing P ha hb hd)

theorem pass_inc₁ (P : Setup A B C D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ a+b+d) :
    Pass P a b d := by
  apply direct P (p:=A) (q:=B) (w:=d) c_grid ha hb rfl
  exact upper P ha (add_nonneg ha hb) hd

theorem pass_inc₂ (P : Setup A B C D) (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hd : 0 ≤ d) :
    Pass P a b d := by
  apply direct P (p:=A) (q:=C) (w:=b) b_grid ha hd (by ring)
  intro y hy
  rw [upper P ha hb (add_nonneg hb hd) y hy]
  unfold h
  ring

theorem pass_inc (P : Setup A B C D) (ha : 0 ≤ a) (hb : 0 ≤ a+b) (hd : 0 ≤ a+b+d) :
    Pass P a b d := by
  rcases le_total 0 b with b₀|b₀
  · exact pass_inc₁ P ha b₀ hd
  have h₁ := pass_inc₂ P (neg_nonneg.mpr b₀) (by linarith : 0 ≤ -b+b) (le_refl 0)
  have h₂ := pass_inc₁ P hb (le_refl 0) (by linarith : 0 ≤ a+b+0+d)
  have add := combine h₁ h₂ (Or.inl ⟨neg_nonneg.mpr b₀,hb⟩) (agree_zero b) (zero_agree d)
    (fun y hy => ⟨y,Or.inr (Or.inl rfl),
      (upper P (neg_nonneg.mpr b₀) (by linarith) (by linarith) y hy).symm,
      (upper P hb (by linarith) (by linarith) y hy).symm⟩)
  rw [show -b+(a+b) = a by ring,add_zero,zero_add] at add
  exact add

theorem pass_dec₁ (P : Setup A B C D) (ha : a ≤ 0) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : a+b+d ≤ 0) : Pass P a b d := by
  apply direct P (p:=B+D) (q:=C+D) (w:=a) u_grid hb hd (by ring)
  intro y hy
  rw [lower P ha (by linarith) ht y hy]
  unfold h
  rw [c_shift P.ha, c_shift (P.ha.trans P.hb.le), c_shift ((P.ha.trans P.hb.le).trans P.hc.le)]
  ring

theorem pass_dec₂ (P : Setup A B C D) (hb : b ≤ 0) (hd : 0 ≤ d)
    (ht : b+d ≤ 0) : Pass P 0 b d := by
  apply direct_two P (p:=C+D) (w:=b) v_grid hd (by ring)
  intro y hy
  rw [lower P le_rfl (by linarith) (by linarith) y hy]
  unfold h
  rw [c_shift (P.ha.trans P.hb.le), c_shift ((P.ha.trans P.hb.le).trans P.hc.le)]
  ring

theorem pass_dec₃ (P : Setup A B C D) (hd : d ≤ 0) : Pass P 0 0 d := by
  apply direct_two P (p:=C+D) (w:=d) w_grid (le_refl 0) (by ring)
  intro y hy
  rw [lower P le_rfl (by linarith) (by linarith) y hy]
  unfold h
  rw [c_shift ((P.ha.trans P.hb.le).trans P.hc.le)]
  ring

theorem pass_dec (P : Setup A B C D) (ha : a ≤ 0) (hd : 0 ≤ d)
    (ht : a+b+d ≤ 0) : Pass P a b d := by
  rcases le_total 0 b with b₀|b₀
  · exact pass_dec₁ P ha b₀ hd ht
  let u := min d (-a)
  have hu : 0 ≤ u := le_min hd (neg_nonneg.mpr ha)
  have hu' : u ≤ d := min_le_left _ _
  have ht₁ : a+0+u ≤ 0 := by linarith [show u ≤ -a from min_le_right _ _]
  have ht₂ : b+(d-u) ≤ 0 := by
    unfold u
    rcases le_total d (-a) with he|he
    · rw [min_eq_left he]; linarith
    · rw [min_eq_right he]; linarith
  have h₁ := pass_dec₁ P ha le_rfl hu ht₁
  have h₂ := pass_dec₂ P b₀ (sub_nonneg.mpr hu') ht₂
  have add := combine h₁ h₂ (agree_zero a) (zero_agree b) (Or.inl ⟨hu,sub_nonneg.mpr hu'⟩)
    (fun y hy => ⟨_,Or.inl rfl,
      (lower P ha (by linarith) ht₁ y hy).symm,
      (lower P le_rfl (by linarith) (by linarith) y hy).symm⟩)
  rw [add_zero,zero_add,show u+(d-u) = d by ring] at add
  exact add

/-- A negative call at the last strike agrees with an optimizer of
any payoff that is nonincreasing above that strike. -/
theorem peel_last {P : Setup A B C D} {e : ℝ} (hp : Pass P a b d)
    (hd : d ≤ 0) (ht : a+b+d ≤ 0) (he : e ≤ 0) : Pass P a b (d+e) := by
  have after (s t : ℝ) (hs : C ≤ s) (hst : s ≤ t) :
      h A B C a b d t ≤ h A B C a b d s := by
    have hb := P.hc.le.trans hs
    have ha := P.hb.le.trans hb
    unfold h
    rw [c_hi ha,c_hi hb,c_hi hs,c_hi (ha.trans hst),c_hi (hb.trans hst),c_hi (hs.trans hst)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hst)]
  have share : ∀ y, Grid A B C D y → ∃ s, Mark A B C D y s ∧
      h A B C a b d s = ψ A B C D a b d y ∧
      h A B C 0 0 e s = ψ A B C D 0 0 e y := by
    intro y hy
    have hcy := c_le P.hd.le (gy P hy)
    rw [lower P le_rfl (by linarith) (by linarith : 0+0+e ≤ 0) y hy]
    rcases le_total C (c D y) with hc|hc
    · exact ⟨_,Or.inl rfl, is_best hcy (Or.inl rfl) (fun x hx _ => after _ _ hc hx),rfl⟩
    obtain ⟨s,hm,hs⟩ := attain A B C D a b d y
    rcases le_total s C with hsc|hsc
    · refine ⟨s,hm,hs,?_⟩
      simp [h,c_lo hsc,c_lo hc]
    · have hy' := hsc.trans (inside hcy hm).2
      have m : Mark A B C D y C :=
        Or.inr (Or.inr (Or.inr (Or.inr (by rw [clip,max_eq_right hc,min_eq_right hy']))))
      refine ⟨C,m,le_antisymm (at_mark m _ _ _) (hs ▸ after _ _ le_rfl hsc),?_⟩
      simp [h,c_lo (le_refl C),c_lo hc]
  simpa using (combine hp (pass_dec₃ P he) (agree_zero a) (agree_zero b) (Or.inr ⟨hd,he⟩) share)

/-- The A to B vertical reaches its cap precisely where the residual
payoff with strikes B,C can start to vary. -/
theorem peel_first {P : Setup A B C D} (ha : 0 ≤ a) (hb : b ≤ 0)
    (hp : Pass P 0 b d) : Pass P a (-a+b) d := by
  have hu : Pass P a (-a) 0 := pass_inc₂ P ha (by linarith) le_rfl
  have share : ∀ y, Grid A B C D y → ∃ s, Mark A B C D y s ∧
      h A B C a (-a) 0 s = ψ A B C D a (-a) 0 y ∧
      h A B C 0 b d s = ψ A B C D 0 b d y := by
    intro y hy
    have hcy := c_le P.hd.le (gy P hy)
    have hbc := P.hc.le
    rw [upper P ha (by linarith) (by linarith : 0 ≤ a+-a+0) y hy]
    have flat (s : ℝ) (hb' : B ≤ s) (hs : s ≤ y) :
        h A B C a (-a) 0 s = h A B C a (-a) 0 y := by
      have ha' := P.hb.le.trans hb'
      unfold h
      rw [c_hi ha',c_hi hb',c_hi (ha'.trans hs),c_hi (hb'.trans hs)]
      ring
    have low (s : ℝ) (hs : s ≤ B) : h A B C 0 b d s = 0 := by
      simp [h,c_lo hs,c_lo (hs.trans hbc)]
    obtain ⟨s,hm,hs⟩ := attain A B C D 0 b d y
    rcases le_total B s with hbs|hbs
    · exact ⟨s,hm,flat s hbs (inside hcy hm).2,hs⟩
    rcases le_total y B with hy'|hy'
    · exact ⟨y,Or.inr (Or.inl rfl),rfl,(low y hy').trans ((low s hbs).symm.trans hs)⟩
    · have hl := (inside hcy hm).1.trans hbs
      have m : Mark A B C D y B :=
        Or.inr (Or.inr (Or.inr (Or.inl (by rw [clip,max_eq_right hl,min_eq_right hy']))))
      exact ⟨B,m,flat B le_rfl hy',(low _ le_rfl).trans ((low _ hbs).symm.trans hs)⟩
  simpa using (combine hu hp (agree_zero a) (Or.inr ⟨neg_nonpos.mpr ha,hb⟩)
    (zero_agree d) share)

end
end Lower.Strip
