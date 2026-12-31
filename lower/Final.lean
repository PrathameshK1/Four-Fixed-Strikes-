import lower.Lift
import lower.First
import lower.Upper
import lower.Hull
import lower.Strip
import lower.Projection

/-! The three-strike obstruction. No finite upper bound on the number of
dates, no nondegeneracy of the quote intervals and no fixed mean are assumed.
The financial interpretation of these faces is Liu's Proposition 37.1. -/
namespace Lower.Frame
noncomputable section

variable (F : Frame) {n : ℕ} (Q : Panel n)

theorem joins : F.Joins :=
  F.joins_of (projection F.hA F.AB F.BC F.hD) (hasMax F.G)
    (stripClosure F.hA F.AB F.BC F.hD)

theorem fixed_slices (a : ℕ) :
    Round.Slices (F.Base Q) (mean n) F.endpoint F.anchor a := by
  rintro ⟨i,b⟩ zero x y hx hy eq
  have sx : F.Slice Q a x.2 x := ⟨hx,rfl⟩
  have sy : F.Slice Q a x.2 y := ⟨hy,eq.symm⟩
  have can := flex_of_joins F.joins ⟨x,sx⟩ i
  have st : ∀ r, F.Choices Q a x.2 i r → F.tag b r = 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact zero z hz.1
  have l : F.Choices Q a x.2 i (x.1 i) := ⟨x,sx,rfl⟩
  have r : F.Choices Q a x.2 i (y.1 i) := ⟨y,sy,rfl⟩
  change F.cut b (x.1 i) = F.cut b (y.1 i)
  cases b <;> simp only [cut,tag,Bool.false_eq_true,if_false,if_true] at st ⊢
  · exact lower_fixed can st _ _ l r
  · exact upper_fixed can st _ _ l r

/-- Even if the initial spread has width, all restrictions have stabilized by round 2. -/
theorem stable (a : ℕ) : F.stage Q (a+2) = F.stage Q 2 :=
  Round.stable_two (F.blends_base Q) (F.endpoint_nonneg Q)
    (F.fixed_slices Q 0) (F.fixed_slices Q 1) a

/-- A weak panel on at most three global strikes has first empty face at most two. -/
theorem three_strike_bound (a : ℕ) (h : ¬ ∃ x, F.stage Q a x) : ¬ ∃ x, F.stage Q 2 x :=
  Round.empty_two (F.blends_base Q) (F.endpoint_nonneg Q)
    (F.fixed_slices Q 0) (F.fixed_slices Q 1) a h

theorem fixed_mean_bound (only : ∀ x y, F.Base Q x → F.Base Q y → x.2 = y.2)
    (a : ℕ) (h : ¬ ∃ x, F.stage Q a x) : ¬ ∃ x, F.stage Q 1 x :=
  Round.empty_one only (F.fixed_slices Q 0) a h

theorem depth_le_two {d : ℕ}
    (empty : ¬ ∃ x, F.stage Q d x) (before : ∀ j < d, ∃ x, F.stage Q j x) :
    d ≤ 2 := le_of_not_gt fun h => F.three_strike_bound Q d empty (before 2 h)

theorem depth_le_one {d : ℕ}
    (only : ∀ x y, F.Base Q x → F.Base Q y → x.2 = y.2)
    (empty : ¬ ∃ x, F.stage Q d x) (before : ∀ j < d, ∃ x, F.stage Q j x) :
    d ≤ 1 := le_of_not_gt fun h => F.fixed_mean_bound Q only d empty (before 1 h)

#print axioms depth_le_two
#print axioms depth_le_one
end
end Lower.Frame
