import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A delayed geometric perturbation and an induction for simultaneous
face deletion. Neither assumes that only one coordinate is deleted. -/

namespace Delayed
noncomputable section

def outflow (c r : ℝ) (n j i : ℕ) : ℝ :=
  if i < j then 0 else c / r^(n-1-i)

def inflow (c r : ℝ) (n j i : ℕ) : ℝ :=
  if i = 0 then 0 else outflow c r n j (i-1)

variable {c r : ℝ} {i j n : ℕ}

theorem outflow_nonneg (hc : 0 < c) (hr : 1 ≤ r) :
    0 ≤ outflow c r n j i := by
  have : 0 < r := by linarith
  unfold outflow
  split <;> first | exact le_rfl | positivity

theorem outflow_pos (hc : 0 < c) (hr : 1 ≤ r) (h : j ≤ i) :
    0 < outflow c r n j i := by
  have : 0 < r := by linarith
  rw [outflow, if_neg (not_lt_of_ge h)]
  positivity

theorem outflow_le (hc : 0 < c) (hr : 1 ≤ r) : outflow c r n j i ≤ c := by
  unfold outflow
  split
  · exact hc.le
  · exact div_le_self hc.le (one_le_pow₀ hr)

theorem next (hc : 0 < c) (hr : 1 ≤ r) (h : i+1 < n) :
    r * outflow c r n j i ≤ outflow c r n j (i+1) := by
  by_cases hj : i < j
  · rw [outflow, if_pos hj, mul_zero]
    exact outflow_nonneg hc hr
  have hh : n-1-i = n-1-(i+1)+1 := by omega
  have : 0 < r := by linarith
  rw [outflow, if_neg hj, outflow, if_neg (by omega), hh, pow_succ]
  apply le_of_eq
  field_simp
  ring

@[simp] theorem input_succ : inflow c r n j (i+1) = outflow c r n j i := by
  simp [inflow]

@[simp] theorem input_zero : inflow c r n j 0 = 0 := by simp [inflow]

theorem terminal (hj : j < n) (hi : i+1 = n) :
    outflow c r n j i = c := by
  rw [outflow, if_neg (by omega), show n - 1 - i = 0 by omega, pow_zero, div_one]

theorem bounds (hc : 0 < c) (hr : 1 ≤ r) (hi : i < n) :
    0 ≤ inflow c r n j i ∧ r * inflow c r n j i ≤ outflow c r n j i ∧
      outflow c r n j i ≤ c := by
  refine ⟨?_,?_,outflow_le hc hr⟩
  · cases i
    · simp
    · rw [input_succ]
      exact outflow_nonneg hc hr
  · cases i
    · rw [input_zero,mul_zero]
      exact outflow_nonneg hc hr
    · rw [input_succ]
      exact next hc hr hi

theorem sheltered (hi : i < j) :
    inflow c r n j i = 0 ∧ outflow c r n j i = 0 := by
  simp [inflow, outflow, hi, show i-1 < j by omega]

theorem exposed (hc : 0 < c) (hr : 1 ≤ r) (hi : j < i) :
    0 < inflow c r n j i := by
  rw [inflow, if_neg (by omega)]
  exact outflow_pos hc hr (by omega)

end

/-- Witness j survives all rounds through j. The previous witness
supplies the missing lower anchor at each later date. -/
theorem survive {P Φ : Type} (face : ℕ → P → Prop) (present : ℕ → Φ → Prop)
    (low zero high : P → ℕ → Φ → ℝ)
    (step : ∀ k v, face k v →
      (∀ i t, present i t →
         ((∀ u, face k u → low u i t = 0) → zero v i t = 0) ∧ 0 < high v i t) →
      face (k+1) v)
    {n : ℕ} (w : ℕ → P) (ok : ∀ j, j < n → face 0 (w j))
    (early : ∀ j, j < n → ∀ i t, present i t → i < j → zero (w j) i t = 0)
    (late : ∀ j, j < n → ∀ i t, present i t → j < i → 0 < low (w j) i t)
    (clean : ∀ j, j < n → ∀ i t, present i t → 0 < high (w j) i t)
    (k j : ℕ) (hkj : k ≤ j) (hj : j < n) : face k (w j) := by
  induction k generalizing j with
  | zero => exact ok j hj
  | succ k ih =>
    apply step k (w j) (ih j (by omega) hj)
    intro i t ht
    refine ⟨?_,clean j hj i t ht⟩
    intro hmiss
    by_cases h : i < j
    · exact early j hj i t ht h
    · exact False.elim ((ne_of_gt (late k (by omega) i t ht (by omega)))
        (hmiss (w k) (ih k le_rfl (by omega))))

end Delayed
