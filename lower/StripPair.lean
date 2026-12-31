import lower.StripMono

/-! Moving-strip extrema of a valley, with the complete two-call transfer. -/
namespace Lower.Strip
noncomputable section

variable {A B C D y s a b d K J t p q : ℝ}

structure Valley (f : ℝ → ℝ) (J : ℝ) : Prop where
  down : ∀ x z, x ≤ z → z ≤ J → f z ≤ f x
  up : ∀ x z, J ≤ x → x ≤ z → f x ≤ f z

def Switch (A B C D a b d t : ℝ) : Prop :=
  (∀ y, Grid A B C D y → y ≤ t →
    h A B C a b d (c D y) = ψ A B C D a b d y) ∧
  (∀ y, Grid A B C D y → t ≤ y →
    h A B C a b d y = ψ A B C D a b d y)

theorem left_end (hj : 0 ≤ J) (ht : t ≤ J+D) : c D t ≤ J :=
  max_le (by linarith) hj

theorem choose_switch (P : Setup A B C D) (hj : 0 ≤ J)
    (hv : Valley (h A B C a b d) J) :
    ∃ t, J ≤ t ∧ t ≤ J+D ∧ h A B C a b d (c D t) = h A B C a b d t := by
  have hr : c D (J+D) = J := by rw [c_hi (by linarith : D ≤ J+D)]; ring
  have h : J ≤ J+D := le_add_of_nonneg_right P.hd.le
  apply exists_switch h (hv.down _ _ (c_le P.hd.le hj) le_rfl)
  rw [hr]; exact hv.up _ _ le_rfl h

theorem valley_switch (P : Setup A B C D) (hj : 0 ≤ J)
    (hv : Valley (h A B C a b d) J)
    (ht : J ≤ t) (ht' : t ≤ J+D)
    (he : h A B C a b d (c D t) = h A B C a b d t) : Switch A B C D a b d t := by
  have hlo := left_end hj ht'
  constructor
  · intro y hy hyt
    apply is_best (c_le P.hd.le (gy P hy)) (Or.inl rfl)
    intro x hx hxy
    rcases le_total x J with hxj|hxj
    · exact hv.down _ _ hx hxj
    · calc
        _ ≤ h A B C a b d t := hv.up _ _ hxj (hxy.trans hyt)
        _ = _ := he.symm
        _ ≤ _ := hv.down _ _ (c_mono D hyt) hlo
  · intro y hy hty
    apply is_best (c_le P.hd.le (gy P hy)) (Or.inr (Or.inl rfl))
    intro x hx hxy
    rcases le_total J x with hxj|hxj
    · exact hv.up _ _ hxj hxy
    · calc
        _ ≤ h A B C a b d (c D t) := hv.down _ _ ((c_mono D hty).trans hx) hxj
        _ = _ := he
        _ ≤ _ := hv.up _ _ ht hty

theorem pair_valley (hkj : K ≤ J) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hf : ∀ x, h A B C a b d x = -p*c K x+q*c J x) :
    Valley (h A B C a b d) J := by
  constructor
  · intro x z hx hz
    rw [hf,hf,c_lo hz,c_lo (hx.trans hz)]
    linarith only [mul_le_mul_of_nonneg_left (c_mono K hx) hp]
  · intro x z hx hz
    rw [hf,hf,c_hi hx,c_hi (hx.trans hz), c_hi (hkj.trans hx),c_hi (hkj.trans (hx.trans hz))]
    linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hz)]

/-- A negative call at K and positive call at J with the rising slope
nonnegative. The switch can be earlier or later than K+D. -/
theorem pass_pair (P : Setup A B C D) (hk : 0 ≤ K) (hkj : K ≤ J)
    (hg : Grid A B C D (K+D)) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hs : a+b+d = -p+q)
    (hf : ∀ x, h A B C a b d x = -p*c K x+q*c J x) : Pass P a b d := by
  have hv := pair_valley hkj hp hpq hf
  have hj := hk.trans hkj
  obtain ⟨t,ht,ht',he⟩ := choose_switch P hj hv
  have sw := valley_switch P hj hv ht ht' he
  have low (y : ℝ) (hy : y ≤ t) :
      h A B C a b d (c D y) = -p*c (K+D) y := by
    rw [hf,c_shift hk,c_lo (left_end hj (hy.trans ht'))]
    ring
  have high (y : ℝ) (hy : t ≤ y) :
      h A B C a b d y = -p*(y-K)+q*(y-J) := by
    rw [hf,c_hi (ht.trans hy),c_hi ((hkj.trans ht).trans hy)]
  rw [low _ le_rfl,high _ le_rfl] at he
  rcases le_total t (K+D) with htu|htu
  · rw [c_lo htu] at he
    apply direct_two P (p:=t) (w:=0) hg (sub_nonneg.mpr hpq) (by linarith)
    intro y hy
    rcases le_total y t with hyt|hyt
    · rw [← sw.1 _ hy hyt, low _ hyt,c_lo hyt,c_lo (hyt.trans htu)]; ring
    · rw [← sw.2 _ hy hyt, high _ hyt,c_hi hyt]
      linarith only [he]
  · rw [c_hi htu] at he
    apply direct_two P (p:=t) (w:=-p) hg (hp.trans hpq) (by linarith)
    intro y hy
    rcases le_total y t with hyt|hyt
    · rw [← sw.1 _ hy hyt, low _ hyt,c_lo hyt]; ring
    · rw [← sw.2 _ hy hyt,high _ hyt,c_hi hyt,c_hi (htu.trans hyt)]
      linarith only [he]

/-- The call increment between the two endpoints of a strip. -/
def span (D K t : ℝ) := c K t - c (K+D) t

theorem span_shift (hk : 0 ≤ K) (D t : ℝ) :
    span D K t = c K t - c K (c D t) := by rw [c_shift hk,span]

theorem span_nonneg (hd : 0 ≤ D) (K t : ℝ) : 0 ≤ span D K t :=
  sub_nonneg.mpr (c_rev t (le_add_of_nonneg_right hd))

theorem span_rev (hkj : K ≤ J) (hd : 0 ≤ D) (t : ℝ) :
    span D J t ≤ span D K t := by
  unfold span
  rw [show c (J+D) t = c J (t-D) by unfold c; rw [show t-(J+D)=t-D-J by ring],
      show c (K+D) t = c K (t-D) by unfold c; rw [show t-(K+D)=t-D-K by ring]]
  linarith only [c_vertical hkj (sub_le_self t hd)]

theorem span_pos (hd : 0 < D) (ht : K < t) : 0 < span D K t := by
  unfold span
  rw [c_hi ht.le]
  rcases le_total t (K+D) with he|he
  · rw [c_lo he]; linarith
  · rw [c_hi he]; linarith

theorem span_flat (hd : 0 ≤ D) (ht : K+D ≤ t) : span D K t = D := by
  unfold span
  rw [c_hi ht, c_hi (by linarith : K ≤ t)]
  ring

theorem span_zero (hd : 0 ≤ D) (ht : t ≤ K) : span D K t = 0 := by
  unfold span
  rw [c_lo ht,c_lo (by linarith : t ≤ K+D)]
  ring

/-- A two-call switch outside its usual switching interval is possible
when one component vanishes, or when the upper branch is flat. -/
theorem pair_switch (P : Setup A B C D) (hk : 0 ≤ K) (hkj : K ≤ J)
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hf : ∀ x, h A B C a b d x = -p*c K x+q*c J x)
    (ht : K < t) (he : p*span D K t = q*span D J t) :
    Switch A B C D a b d t := by
  have hj := hk.trans hkj
  have hv := pair_valley hkj hp hpq hf
  rcases le_total t J with hu|hu
  · have hp₀ : p = 0 := by
      rw [span_zero P.hd.le hu,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (span_pos P.hd ht))
    have inc (x z : ℝ) (hx : x ≤ z) :
        h A B C a b d x ≤ h A B C a b d z := by
      rw [hf,hf,hp₀]
      linarith only [mul_le_mul_of_nonneg_left (c_mono J hx) (hp.trans hpq)]
    constructor
    · intro y hy hyt
      have hl := c_le P.hd.le (gy P hy)
      rw [ψ_upper hl inc,hf,hf,hp₀,c_lo (hyt.trans hu),c_lo (hl.trans (hyt.trans hu))]; ring
    · exact fun y hy _ => (ψ_upper (c_le P.hd.le (gy P hy)) inc).symm
  rcases le_total t (J+D) with hu'|hu'
  · apply valley_switch P hj hv hu hu'
    rw [hf,hf]
    rw [span_shift hk,span_shift hj] at he
    linarith only [he]
  · have hp₀ : p = q := by
      rw [span_flat P.hd.le (by linarith : K+D ≤ t),span_flat P.hd.le hu'] at he
      exact mul_right_cancel₀ (ne_of_gt P.hd) he
    have dec (x z : ℝ) (hx : x ≤ z) :
        h A B C a b d z ≤ h A B C a b d x := by
      rw [hf,hf,← hp₀]
      linarith only [mul_le_mul_of_nonneg_left (c_vertical hkj hx) hp]
    constructor
    · exact fun y hy _ => (ψ_lower (c_le P.hd.le (gy P hy)) dec).symm
    · intro y hy hty
      have hy' := hu'.trans hty
      have hDj : J ≤ c D y := le_trans (show J ≤ y-D by linarith) (le_max_left _ _)
      have hJ := hDj.trans (c_le P.hd.le (gy P hy))
      rw [ψ_lower (c_le P.hd.le (gy P hy)) dec,hf,hf,← hp₀,
          c_hi hJ,c_hi hDj,c_hi (hkj.trans hJ),c_hi (hkj.trans hDj)]
      ring

/-- Two switches bounding a grid gap use a common endpoint at every node. -/
theorem add_switch {P : Setup A B C D} {a' b' d' u : ℝ}
    (h₁ : Pass P a b d) (h₂ : Pass P a' b' d')
    (ha : Agree a a') (hb : Agree b b') (hd : Agree d d')
    (s₁ : Switch A B C D a b d t) (s₂ : Switch A B C D a' b' d' u)
    (htu : t ≤ u) (gap : ∀ y, Grid A B C D y → y ≤ t ∨ u ≤ y) :
    Pass P (a+a') (b+b') (d+d') := by
  apply combine h₁ h₂ ha hb hd
  intro y hy
  rcases gap y hy with hx|hx
  · exact ⟨_,Or.inl rfl,s₁.1 _ hy hx,s₂.1 _ hy (hx.trans htu)⟩
  · exact ⟨_,Or.inr (Or.inl rfl),s₁.2 _ hy (htu.trans hx),s₂.2 _ hy hx⟩

end
end Lower.Strip
