import four.Market
import Mathlib.Data.Real.Archimedean

/-!
# No integrality assumption on settlement marks

A shadow node on this grid is an integer. Its accompanying settlement
can be anywhere in the real strip. Replacing an atom with two adjacent
integer marks leaves every integer-strike premium, excess, shadow call
and endpoint mass unchanged.
-/
namespace Four
noncomputable section

def addMark (y : ℕ) (s u : ℝ) (p : Row) : Row :=
  ⟨u+p.mass, fun k => u*((y-k:ℕ):ℝ)+p.C k, fun k => u*max (s-k) 0+p.F k,
    (if y=0 then u else 0)+p.zero,
    (if y=6 then u else 0)+p.low,
    (if y=27 then u else 0)+p.high, p.excess⟩

inductive RealLegal : Row → Prop where
  | empty (r : ℝ) : 0 ≤ r → RealLegal (ray r)
  | add {p : Row} (y : ℕ) (s u : ℝ) :
      y ∈ grid → 0 ≤ s → s ≤ y → (y:ℝ) ≤ s+6 → 0 ≤ u →
      RealLegal p → RealLegal (addMark y s u p)

private lemma intrinsic (k a : ℕ) :
    max ((a:ℝ)-k) 0 = ((a-k:ℕ):ℝ) := by
  rcases le_total k a with h|h
  · rw [Nat.cast_sub h,max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero, max_eq_right (by exact sub_nonpos.mpr (by exact_mod_cast h))]

theorem at_mark (y s : ℕ) (u : ℝ) (p : Row) : addMark y s u p = addPoint y s u p := by
  simp [addMark,addPoint,intrinsic]

private lemma interp {a : ℕ} {s : ℝ} (ha : (a:ℝ) ≤ s) (hb : s ≤ (a:ℝ)+1)
    (u : ℝ) (k : ℕ) :
    u*max (s-k) 0 =
      (u*(a+1-s))*((a-k:ℕ):ℝ) + (u*(s-a))*((a+1-k:ℕ):ℝ) := by
  by_cases h : k ≤ a
  · have h1 : (k:ℝ) ≤ s := (show (k:ℝ) ≤ a by exact_mod_cast h).trans ha
    rw [max_eq_left (sub_nonneg.mpr h1), Nat.cast_sub h,
      Nat.cast_sub (show k ≤ a+1 by omega), Nat.cast_add, Nat.cast_one]
    ring
  · have hi : (a:ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
    rw [max_eq_right (sub_nonpos.mpr (hb.trans hi)),Nat.sub_eq_zero_of_le (by omega : a ≤ k),
      Nat.sub_eq_zero_of_le (by omega : a+1 ≤ k)]
    simp

theorem split_mark (y a : ℕ) {s : ℝ} (ha : (a:ℝ) ≤ s) (hb : s ≤ (a:ℝ)+1) (u : ℝ) (p : Row) :
    addMark y s u p =
    addPoint y a (u*(a+1-s)) (addPoint y (a+1) (u*(s-a)) p) := by
  simp only [addMark,addPoint,Row.mk.injEq]
  refine ⟨by ring,?_,?_,?_,?_,?_,trivial⟩
  · funext k; ring
  · funext k; rw [interp ha hb u k]; ring
  all_goals split <;> ring

theorem real_iff (p : Row) : RealLegal p ↔ Legal p := by
  constructor
  · intro hp
    induction hp with
    | empty r hr => exact Legal.empty r hr
    | add y s u hy hs hlo hhi hu _ ih =>
      let a := ⌊s⌋₊
      have ha : (a:ℝ) ≤ s := Nat.floor_le hs
      have hb : s < (a:ℝ)+1 := Nat.lt_floor_add_one s
      have h1 : a ≤ y := by exact_mod_cast (ha.trans hlo)
      have h2 : y ≤ a+6 := by
        have l : (y:ℝ) < (a:ℝ)+7 := by linarith
        have k : y < a+7 := by exact_mod_cast l
        omega
      rcases ha.eq_or_lt with h|h
      · rw [← h,at_mark]
        exact Legal.add _ _ _ hy h1 h2 hu ih
      · have h3 : a+1 ≤ y := by
          have k : a < y := by exact_mod_cast (h.trans_le hlo)
          omega
        rw [split_mark y a ha hb.le]
        exact Legal.add _ _ _ hy h1 h2 (mul_nonneg hu (by linarith))
          (Legal.add _ _ _ hy h3 (by omega) (mul_nonneg hu (by linarith)) ih)
  · intro hp
    induction hp with
    | empty r hr => exact RealLegal.empty r hr
    | add y s u hy hlo hhi hu _ ih =>
      rw [← at_mark]
      exact RealLegal.add _ _ _ hy (by positivity) (by exact_mod_cast hlo)
        (by exact_mod_cast hhi) hu ih

#print axioms real_iff
end
end Four
