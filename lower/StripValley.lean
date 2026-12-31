import lower.StripCross

/-! Three-call valleys whose downward jumps do not coexist.
Both flat and strictly rising final branches are included. -/
namespace Lower.Strip
noncomputable section

variable {A B C D y s a b d t : ℝ}

/-- Negative first and last components with a nonnegative tail slope.
The middle component is then automatically nonnegative. -/
structure Capped (a b d : ℝ) : Prop where
  first : a ≤ 0
  last : d ≤ 0
  slope : 0 ≤ a+b+d

theorem Capped.mid (hf : Capped a b d) : 0 ≤ a+b := by
  linarith only [hf.slope,hf.last]
theorem Capped.bid (hf : Capped a b d) : 0 ≤ b := by
  linarith only [hf.mid,hf.first]

theorem cap_valley (P : Setup A B C D) (hf : Capped a b d) :
    Valley (h A B C a b d) B := by
  constructor
  · intro x z h1 h2
    have h3 := h2.trans P.hc.le
    unfold h
    rw [c_lo h2,c_lo (h1.trans h2),c_lo h3,c_lo (h1.trans h3)]
    linarith only [mul_le_mul_of_nonpos_left (c_mono A h1) hf.first]
  · intro x z h1 h2
    have h3 := P.hb.le.trans h1
    unfold h
    rw [c_hi h1,c_hi (h1.trans h2),c_hi h3,c_hi (h3.trans h2)]
    linarith only [mul_nonneg hf.slope (sub_nonneg.mpr h2),
      mul_le_mul_of_nonpos_left (c_step (K:=C) h2) hf.last]

theorem cap_low (P : Setup A B C D) (hy : y ≤ B+D) :
    h A B C a b d (c D y) = a*c (A+D) y := by
  have h₀ := left_end (P.ha.trans P.hb.le) hy
  unfold h
  rw [c_shift P.ha,c_lo h₀,c_lo (h₀.trans P.hc.le)]
  ring

theorem cap_up (P : Setup A B C D) (hy : B ≤ y) :
    h A B C a b d y = a*(y-A)+b*(y-B)+d*c C y := by
  unfold h
  rw [c_hi hy,c_hi (P.hb.le.trans hy)]

theorem cap_tail (P : Setup A B C D) (hy : C ≤ y) :
    h A B C a b d y = a*(y-A)+b*(y-B)+d*(y-C) := by
  rw [cap_up P (P.hc.le.trans hy),c_hi hy]

theorem cap_before (P : Setup A B C D) (hf : Capped a b d)
    (hb : B ≤ t) (hd : t ≤ B+D) (hu : t ≤ A+D)
    (he : h A B C a b d (c D t) = h A B C a b d t) :
    Pass P a b d := by
  have sw := valley_switch P (P.ha.trans P.hb.le) (cap_valley P hf) hb hd he
  rw [cap_low P hd,c_lo hu] at he
  rcases le_total t C with htc|htc
  · rw [cap_up P hb,c_lo htc] at he
    apply direct_two P (p:=t) (w:=d) c_grid hf.mid rfl
    intro y hy
    rcases le_total y t with hyt|hyt
    · rw [← sw.1 _ hy hyt,cap_low P (hyt.trans hd),c_lo (hyt.trans hu),
          c_lo hyt,c_lo (hyt.trans htc)]
      ring
    · rw [← sw.2 _ hy hyt,cap_up P (hb.trans hyt),c_hi hyt]
      linarith only [he]
  · rw [cap_tail P htc] at he
    apply direct_two P (p:=t) (w:=0) c_grid hf.slope (by ring)
    intro y hy
    rcases le_total y t with hyt|hyt
    · rw [← sw.1 _ hy hyt,cap_low P (hyt.trans hd),c_lo (hyt.trans hu),c_lo hyt]
      ring
    · rw [← sw.2 _ hy hyt,cap_tail P (htc.trans hyt),c_hi hyt]
      linarith only [he]

theorem cap_after (P : Setup A B C D) (hf : Capped a b d)
    (hb : B ≤ t) (hd : t ≤ B+D) (hc : C ≤ t)
    (he : h A B C a b d (c D t) = h A B C a b d t) :
    Pass P a b d := by
  rcases le_total t (A+D) with hu|hu
  · exact cap_before P hf hb hd hu he
  have sw := valley_switch P (P.ha.trans P.hb.le) (cap_valley P hf) hb hd he
  rw [cap_low P hd,c_hi hu,cap_tail P hc] at he
  have hs : 0 ≤ b+d := by linarith only [hf.slope,hf.first]
  apply direct_two P (p:=t) (w:=a) u_grid hs (by ring)
  intro y hy
  rcases le_total y t with hyt|hyt
  · rw [← sw.1 _ hy hyt,cap_low P (hyt.trans hd),c_lo hyt]; ring
  · rw [← sw.2 _ hy hyt,cap_tail P (hc.trans hyt),c_hi hyt,c_hi (hu.trans hyt)]
    linarith only [he]

/-- On the closed potential crossing interval the tie has a linear
equation in the two leading coefficients. -/
theorem tie_iff (P : Setup A B C D)
    (hl : max B (A+D) ≤ t) (hr : t ≤ min C (B+D)) :
    h A B C a b d (c D t) = h A B C a b d t ↔ a*D+b*(t-B) = 0 := by
  obtain ⟨hb,hu⟩ := max_le_iff.mp hl
  obtain ⟨hc,hd⟩ := le_min_iff.mp hr
  rw [cap_low P hd,cap_up P hb,c_hi hu,c_lo hc]
  constructor <;> intro hx <;> linarith only [hx]

/-- At a boundary the comparison is either a one-negative test or
a degenerate monotone one. -/
theorem cap_edge (P : Setup A B C D) (hf : Capped a b d)
    (hl : max B (A+D) ≤ t) (hr : t ≤ min C (B+D))
    (he : a*D+b*(t-B) = 0) (edge : t = max B (A+D) ∨ t = min C (B+D)) :
    Pass P a b d := by
  have hs := (tie_iff (a:=a) (b:=b) (d:=d) P hl hr).mpr he
  obtain ⟨hb,hu⟩ := max_le_iff.mp hl
  obtain ⟨hc,hd⟩ := le_min_iff.mp hr
  rcases edge with edge|edge
  · rcases le_total B (A+D) with h₁|h₁
    · rw [max_eq_right h₁] at edge
      exact cap_before P hf hb hd edge.le hs
    · rw [max_eq_left h₁] at edge
      rw [edge,sub_self,mul_zero,add_zero] at he
      have ha := (mul_eq_zero.mp he).resolve_right P.hd.ne'
      exact pass_inc P ha.ge hf.mid hf.slope
  · rcases le_total C (B+D) with h₁|h₁
    · rw [min_eq_left h₁] at edge
      exact cap_after P hf hb hd edge.ge hs
    · rw [min_eq_right h₁] at edge
      rw [edge,add_sub_cancel_left,← add_mul] at he
      have h₀ := (mul_eq_zero.mp he).resolve_right P.hd.ne'
      exact pass_nonneg_last P (by linarith only [hf.slope,h₀])

/-- The interior of the crossing interval contains no original grid point. -/
theorem grid_gap (P : Setup A B C D) (y : ℝ) (hy : Grid A B C D y) :
    y ≤ max B (A+D) ∨ min C (B+D) ≤ y := by
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ((P.ha.trans P.hb.le).trans (le_max_left _ _))
  · exact Or.inl ((le_add_of_nonneg_left P.ha).trans (le_max_right _ _))
  · exact Or.inl (P.hb.le.trans (le_max_left _ _))
  · exact Or.inl (le_max_left _ _)
  · exact Or.inr (min_le_left _ _)
  · exact Or.inl (le_max_right _ _)
  · exact Or.inr (min_le_right _ _)
  · exact Or.inr ((min_le_left _ _).trans (le_add_of_nonneg_right P.hd.le))

end
end Lower.Strip
