import lower.StripValley

/-! Split a switch strictly inside the empty grid interval between its
two endpoints. Both summands use the same side of each active quote. -/
namespace Lower.Strip
noncomputable section

variable {A B C D a b d t x y z l r η : ℝ}

theorem tilt (hd : 0 < D) (hy : 0 ≤ y) (hl : B ≤ l) (hr : l ≤ B+D)
    (he : x*D + y*(l-B) = 0) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Capped x y (-(η*(x+y))) := by
  have hx : x ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hd
    linarith only [he,mul_nonneg hy (sub_nonneg.mpr hl)]
  have hxy : 0 ≤ x+y := by
    apply nonneg_of_mul_nonneg_left _ hd
    linarith only [he,mul_nonneg hy (sub_nonneg.mpr hr)]
  exact ⟨hx,neg_nonpos.mpr (mul_nonneg hη hxy),
    by linarith only [mul_nonneg (sub_nonneg.mpr hη') hxy]⟩

/-- Split the leading coefficients into two directions with prescribed
ties at l and r. The total third coefficient is then divided in the
ratio of the two rising slopes. -/
theorem split_coefficients (hd : 0 < D) (hf : Capped a b d) (hmid : 0 < a+b)
    (hl : B ≤ l) (hr : r ≤ B+D) (htl : l < t) (htr : t < r)
    (he : a*D + b*(t-B) = 0) :
    ∃ a₁ b₁ d₁ a₂ b₂ d₂ : ℝ,
      Capped a₁ b₁ d₁ ∧ Capped a₂ b₂ d₂ ∧
      a₁*D+b₁*(l-B) = 0 ∧ a₂*D+b₂*(r-B) = 0 ∧
      a₁+a₂ = a ∧ b₁+b₂ = b ∧ d₁+d₂ = d := by
  have hlr := htl.trans htr
  have hp := sub_pos.mpr hlr
  let b₁ := b*(r-t)/(r-l)
  let a₁ := -(b₁*(l-B)/D)
  have hb₁ : 0 ≤ b₁ := div_nonneg (mul_nonneg hf.bid (sub_nonneg.mpr htr.le)) hp.le
  have hb₂ : 0 ≤ b-b₁ := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left htl.le r) hf.bid)
  have hmass : b₁*(r-l) = b*(r-t) := div_mul_cancel₀ _ hp.ne'
  have ha₁ : a₁*D + b₁*(l-B) = 0 := by
    unfold a₁
    rw [neg_mul,div_mul_cancel₀ _ hd.ne']
    ring
  have ha₂ : (a-a₁)*D+(b-b₁)*(r-B) = 0 := by
    linarith only [he,ha₁,hmass]
  let η := -d/(a+b)
  have hη : 0 ≤ η := div_nonneg (neg_nonneg.mpr hf.last) hmid.le
  have hη' : η ≤ 1 := (div_le_iff₀ hmid).mpr (by linarith only [hf.slope])
  have heη : η*(a+b) = -d := div_mul_cancel₀ _ hmid.ne'
  have hf₁ := tilt hd hb₁ hl (hlr.le.trans hr) ha₁ hη hη'
  have hf₂ := tilt hd hb₂ (hl.trans hlr.le) hr ha₂ hη hη'
  exact ⟨_,_,_,_,_,_,hf₁,hf₂,ha₁,ha₂,by ring,by ring,by linarith only [heη]⟩

theorem cap_middle (P : Setup A B C D) (hf : Capped a b d) (hmid : 0 < a+b)
    (hl : max B (A+D) < t) (hr : t < min C (B+D))
    (he : h A B C a b d (c D t) = h A B C a b d t) :
    Pass P a b d := by
  let l := max B (A+D)
  let r := min C (B+D)
  have hlr : l ≤ r := (hl.trans hr).le
  have h₁ : B ≤ l := le_max_left _ _
  have h₂ : r ≤ B+D := min_le_right _ _
  obtain ⟨a₁,b₁,d₁,a₂,b₂,d₂,hf₁,hf₂,he₁,he₂,ha,hb,hd⟩ :=
    split_coefficients P.hd hf hmid h₁ h₂ hl hr ((tie_iff P hl.le hr.le).mp he)
  have step₁ := cap_edge P hf₁ le_rfl hlr he₁ (Or.inl rfl)
  have step₂ := cap_edge P hf₂ hlr le_rfl he₂ (Or.inr rfl)
  have hv₁ := valley_switch P (P.ha.trans P.hb.le) (cap_valley P hf₁)
    h₁ (hlr.trans h₂) ((tie_iff P le_rfl hlr).mpr he₁)
  have hv₂ := valley_switch P (P.ha.trans P.hb.le) (cap_valley P hf₂)
    (h₁.trans hlr) h₂ ((tie_iff P hlr le_rfl).mpr he₂)
  have sum := add_switch step₁ step₂ (Or.inr ⟨hf₁.first,hf₂.first⟩)
    (Or.inl ⟨hf₁.bid,hf₂.bid⟩) (Or.inr ⟨hf₁.last,hf₂.last⟩)
    hv₁ hv₂ hlr (grid_gap P)
  rwa [ha,hb,hd] at sum

theorem pass_cap (P : Setup A B C D) (hf : Capped a b d) : Pass P a b d := by
  rcases hf.mid.eq_or_lt with hz|hmid
  · exact pass_nonneg_last P (by linarith only [hf.slope,hz])
  obtain ⟨t,hb,hd,he⟩ := choose_switch P (P.ha.trans P.hb.le) (cap_valley P hf)
  rcases le_or_gt t (A+D) with hu|hu
  · exact cap_before P hf hb hd hu he
  rcases le_or_gt C t with hc|hc
  · exact cap_after P hf hb hd hc he
  have hl := max_le hb hu.le
  have hr := le_min hc.le hd
  rcases hl.eq_or_lt with h₁|h₁
  · exact cap_edge P hf hl hr ((tie_iff P hl hr).mp he) (Or.inl h₁.symm)
  rcases hr.eq_or_lt with h₂|h₂
  · exact cap_edge P hf hl hr ((tie_iff P hl hr).mp he) (Or.inr h₂)
  exact cap_middle P hf hmid h₁ h₂ he

theorem pass_all (P : Setup A B C D) (a b d : ℝ) : Pass P a b d := by
  rcases le_total 0 d with hd|hd
  · exact pass_nonneg_last P hd
  have aux (e : ℝ) (he : e ≤ 0) (hs : 0 ≤ a+b+e) : Pass P a b e := by
    rcases le_total 0 a with ha|ha
    · exact pass_inc P ha (by linarith only [he,hs]) hs
    · exact pass_cap P ⟨ha,he,hs⟩
  rcases le_total 0 (a+b+d) with h₁|h₁
  · exact aux d hd h₁
  rcases le_total (a+b) 0 with h₂|h₂
  · have hw : Pass P a b 0 := pass_nonneg_last P le_rfl
    simpa using peel_last hw le_rfl (by linarith) hd
  · have hw := aux (-(a+b)) (neg_nonpos.mpr h₂) (by linarith)
    have hz := peel_last hw (neg_nonpos.mpr h₂) (by linarith)
      (show d+(a+b) ≤ 0 by linarith)
    rwa [show -(a+b)+(d+(a+b)) = d by ring] at hz

end
end Lower.Strip
