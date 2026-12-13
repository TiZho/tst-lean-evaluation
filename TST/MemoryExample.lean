module

public import TST.MemoryError
public import TST.ReductionError
public import TST.ContractionError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Chapter24
open Real Set

/-- §24.1. The truncated tail is a residual in the vector field. -/
theorem memory_tail (f g : ℝ → ℝ) (h t : ℝ)
    (hf : ∀ s ∈ Ioc (min t h) t, ‖f s‖ ≤ (2*3) * exp (-2*s))
    (hg : ∀ s ∈ Ioc (min t h) t, ‖g s‖ ≤ (1*2) * exp (-2*s)) :
    ‖(∫ s in min t h..t, f s) + (∫ s in min t h..t, g s)‖ ≤
      4 * (exp (-2 * min t h) - exp (-2*t)) ∧
    4 * (exp (-2 * min t h) - exp (-2*t)) ≤ 4 * exp (-2*h) := by
  simpa only [zero_add, show ((2:ℝ)*3 + 1*2)/2 = 4 by norm_num] using
    MemoryError.residual f g 0 (2*3) (1*2) 2 h t 0
      (by norm_num) (by norm_num) (by simp) hf hg

theorem memory_threshold (h : ℝ) : 4 * exp (-2*h) ≤ 0.05 ↔ log 80 / 2 ≤ h := by
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm h,
    log_le_iff_le_exp (by norm_num)]
  constructor <;> intro H <;> linarith

theorem threshold_bounds : 2.1910 < log 80 / 2 ∧ log 80 / 2 < 2.19105 := by
  rw [show (80:ℝ) = 2^4 * 5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

private theorem decay : 0.13533528 < exp (-2) ∧ exp (-2) < 0.13533529 := by
  rw [exp_neg, show exp 2 = exp 1 ^ 2 by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add, pow_two], ← one_div]
  have lo := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hi := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide : (2:ℕ) ≠ 0)
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem tail_bounds :
    0.531425 < 4 * (exp (-2) - exp (-6)) ∧
    4 * (exp (-2) - exp (-6)) < 0.531435 ∧
    4 * (exp (-2) - exp (-6)) < 4 * exp (-2) ∧
    0.541335 < 4 * exp (-2) ∧ 4 * exp (-2) < 0.541345 := by
  rw [show (-6:ℝ) = (3:ℕ)*(-2:ℝ) by norm_num, exp_nat_mul]
  have lo := pow_lt_pow_left₀ decay.1 (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have hi := pow_lt_pow_left₀ decay.2 (exp_pos _).le (by decide : (3:ℕ) ≠ 0)
  obtain ⟨hl, hu⟩ := decay
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- This second calculation starts with a separate residual of 0.02. -/
def stateError (t : ℝ) := 0.1 * exp (-2*t) + 0.01 * (1 - exp (-2*t))

open scoped RealInnerProductSpace

theorem contraction_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (conv : Convex ℝ D) (f : ℝ → E → E)
    (J : ℝ → E → E →L[ℝ] E) (x y r : ℝ → E)
    (df : ∀ t ∈ Ico (0:ℝ) 1, ∀ z ∈ D, HasFDerivAt (f t) (J t z) z)
    (jac : ∀ t ∈ Ico (0:ℝ) 1, ∀ z ∈ D, ∀ v, ⟪v, J t z v⟫ ≤ -2 * ‖v‖^2)
    (domain : ∀ t ∈ Ico (0:ℝ) 1, x t ∈ D ∧ y t ∈ D)
    (dx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (f t (x t) + r t) t)
    (dy : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (f t (y t)) t)
    (err : ∀ t ∈ Ico (0:ℝ) 1, ‖r t‖ ≤ 0.02) (init : ‖x 0 - y 0‖ = 0.1) :
    dist (x 1) (y 1) ≤ stateError 1 := by
  have h := ContractionError.contraction D conv f J x y r 1 2 0.02 (by norm_num)
    df jac domain dx dy err 1 (by constructor <;> norm_num)
  rw [dist_eq_norm]
  rw [init] at h
  unfold stateError
  linarith

theorem sharp_dynamics : stateError 0 = 0.1 ∧
    ∀ t, HasDerivAt stateError (-2 * stateError t + 0.02) t := by
  refine ⟨by simp [stateError], fun t => ?_⟩
  have d := ((hasDerivAt_id' t).const_mul (-2)).exp
  apply ((d.const_mul 0.1).add ((d.const_sub 1).const_mul 0.01)).congr_deriv
  unfold stateError
  ring

theorem state_bounds : 0.022175 < stateError 1 ∧ stateError 1 < 0.022185 := by
  unfold stateError
  rw [mul_one]
  constructor <;> linarith [decay.1, decay.2]

theorem margins : 0.01 < stateError 1 ∧ stateError 1 ≤ 0.03 := by
  constructor <;> linarith [state_bounds.1, state_bounds.2]

theorem guard_covered {E : Type*} [PseudoMetricSpace E] {g : E → ℝ}
    (lip : LipschitzWith 1 g) {x y : E} (err : dist x y ≤ stateError 1)
    (margin : 0.03 ≤ g y) : 0 ≤ g x := by
  apply ReductionError.guard_margin lip err
  simpa using margins.2.trans margin

end TST.Chapter24
