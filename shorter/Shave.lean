import shorter.CapNecessary

/-!
# A redistribution at the two initial dates

Move a units at (21,21) to (27,27) and subtract 6a units of excess.
All ordinates at strikes at most 21 stay fixed. Higher shadow calls
decrease. Applying the same change to the first two rows is therefore
compatible with every forward calendar comparison.
-/
namespace Shorter.Capped
noncomputable section
open Four (Row Legal grid addPoint ray rowF rowO Calendar State)

def shift (a : ℝ) (k : ℕ) : ℝ :=
  a*((27-k:ℕ):ℝ) - a*((21-k:ℕ):ℝ) - 6*a

def shave (a : ℝ) (p : Row) : Row :=
  {p with C := fun k => p.C k + shift a k, F := fun k => p.F k + shift a k,
          high := p.high+a, excess := p.excess-6*a}

lemma shift_zero (a : ℝ) {k : ℕ} (hk : k ≤ 21) : shift a k = 0 := by
  unfold shift
  rw [Nat.cast_sub hk,Nat.cast_sub (show k ≤ 27 by omega)]
  push_cast
  ring

lemma move_add (a : ℝ) (k l : ℕ) (u : ℝ) (p : Row) :
    shave a (addPoint k l u p) = addPoint k l u (shave a p) := by
  simp only [shave,addPoint,add_assoc]

lemma move_special (a u : ℝ) (p : Row) :
    shave a (addPoint 21 21 u p) =
      addPoint 27 27 a (addPoint 21 21 (u-a) (bump (-6*a) p)) := by
  simp only [addPoint,bump,shave,shift,Row.mk.injEq]
  norm_num
  refine ⟨by ring,?_,?_,by ring,by ring⟩
  all_goals funext k; ring

lemma lawful {p : Row} (hp : Legal p) (z : ℝ) (hz : 0 ≤ p.excess+z) : Legal (bump z p) := by
  induction hp with
  | empty r hr => exact Legal.empty (r+z) hz
  | add y s u hy hsy hys hu _ ih =>
    have e : ∀ p, bump z (addPoint y s u p) = addPoint y s u (bump z p) := by
      intro p
      simp only [bump,addPoint,add_assoc]
    rw [e]
    exact Legal.add y s u hy hsy hys hu (ih hz)

lemma move_possible {p : Row} {a u : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) (he : 6*a ≤ p.excess)
    (hp : Legal p) : Legal (shave a (addPoint 21 21 u p)) := by
  rw [move_special]
  apply Legal.add _ _ _ (by decide) (by decide) (by decide) ha
  apply Legal.add _ _ _ (by decide) (by decide) (by decide) (sub_nonneg.mpr hu)
  exact lawful hp _ (by linarith only [he])

lemma move_append {y s : ℕ} {u a : ℝ} {p : Row} (hy : y ∈ grid) (hs : s ≤ y) (ht : y ≤ s+6)
    (hu : 0 ≤ u) (hp : Legal (shave a p)) : Legal (shave a (addPoint y s u p)) := by
  rw [move_add]
  exact .add _ _ _ hy hs ht hu hp

lemma initial_law {n z : ℝ} (hn : 2 ≤ n) (hz : 0 ≤ z) (hu : z ≤ 1) :
    Legal (shave (640*n) (rowO n 0 0 z)) ∧ Legal (shave (640*n) (rowF n 0 0 z)) := by
  constructor
  · unfold rowO
    repeat' first
      | apply move_possible (by linarith) (by linarith) (by simp [addPoint,ray]; linarith)
      | apply move_append (by decide) (by decide) (by decide) (by linarith)
      | apply Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith)
      | apply Legal.empty _ (by linarith)
  · unfold rowF
    repeat' first
      | apply move_possible (by linarith) (by linarith) (by simp [addPoint,ray]; linarith)
      | apply move_append (by decide) (by decide) (by decide) (by linarith)
      | apply Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith)
      | apply Legal.empty _ (by linarith)

lemma shave_state {n m a : ℝ} {p : Row} (st : State n m p) (ok : Legal (shave a p)) :
    State n m (shave a p) := by
  exact ⟨ok,st.2.1,by simp [shave,shift_zero _ (show 0 ≤ 21 by decide),st.2.2]⟩

lemma ordered {p q : Row} (h : Calendar p q) (a : ℝ) : Calendar (shave a p) (shave a q) :=
  fun k hk => add_le_add (h k hk) (le_refl _)

lemma lowered {p q : Row} (h : Calendar p q) {a : ℝ} (ha : 0 ≤ a) : Calendar (shave a p) q := by
  intro k hk
  have e : ((27-k:ℕ):ℝ) ≤ (21-k:ℕ) + (6:ℝ) := by
    exact_mod_cast (show 27-k ≤ 21-k+6 by omega)
  simp only [shave,shift]
  linarith only [h k hk,mul_le_mul_of_nonneg_left e ha]

end
end Shorter.Capped
