module

public import TST.StockAccounting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace TST.Stiffness
open Filter Real
open scoped Topology

/-- §26.5. A spring and a viscous damper in parallel, with negligible inertia. -/
structure Spring where
  k : ℝ
  b : ℝ
  hk : 0 < k
  hb : 0 < b

namespace Spring
variable (s : Spring)

def force (x v : ℝ) := s.k * x + s.b * v
def staticLaw (x : ℝ) := s.force x 0
def timeConstant := s.b / s.k

/-- Response to a unit force applied from time zero, with initial extension zero.
The formula extends to real times to allow ordinary derivatives at zero. -/
def step (t : ℝ) := (1 - exp (-(s.k / s.b) * t)) / s.k
def speed (t : ℝ) := exp (-(s.k / s.b) * t) / s.b

theorem static_eq (x : ℝ) : s.staticLaw x = s.k * x := by simp [staticLaw, force]

theorem step_initial : s.step 0 = 0 := by simp [step]

theorem step_derivative (t : ℝ) : HasDerivAt s.step (s.speed t) t := by
  have d := ((hasDerivAt_id' t).const_mul (-(s.k / s.b))).exp
  apply ((d.const_sub 1).div_const s.k).congr_deriv
  unfold speed
  field_simp [s.hk.ne', s.hb.ne']

theorem step_force (t : ℝ) : s.force (s.step t) (s.speed t) = 1 := by
  unfold force step speed
  rw [mul_div_cancel₀ _ s.hk.ne', mul_div_cancel₀ _ s.hb.ne']
  ring

/-- The integrating factor makes the difference of two solutions constant. -/
theorem step_unique {x v : ℝ → ℝ} (initial : x 0 = 0)
    (dx : ∀ t ≥ 0, HasDerivAt x (v t) t) (law : ∀ t ≥ 0, s.force (x t) (v t) = 1)
    {T : ℝ} (hT : 0 ≤ T) : x T = s.step T := by
  let f (t : ℝ) := exp (s.k / s.b * t) * (x t - s.step t)
  have zero (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f 0 t := by
    have d := ((hasDerivAt_id' t).const_mul (s.k / s.b)).exp
    apply (d.mul ((dx t ht).sub (s.step_derivative t))).congr_deriv
    have eq := (law t ht).trans (s.step_force t).symm
    unfold force at eq
    have cancel : s.k / s.b * (x t - s.step t) + (v t - s.speed t) = 0 := by
      field_simp [s.hb.ne']
      linarith
    rw [Pi.sub_apply]
    linear_combination exp (s.k / s.b * t) * cancel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (f := f)
    (f' := fun _ => (0:ℝ)) (fun t ht => zero t (by rw [Set.uIcc_of_le hT] at ht; exact ht.1))
    intervalIntegrable_const
  have eq : f T = f 0 := sub_eq_zero.mp (by simpa using h.symm)
  simpa [f, initial, s.step_initial, (exp_pos _).ne', sub_eq_zero] using eq

theorem step_limit : Tendsto s.step atTop (𝓝 (1 / s.k)) := by
  have decay := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (div_pos s.hk s.hb)))
  unfold step
  simpa [Function.comp_def] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub decay).div_const s.k

theorem step_increasing : StrictMono s.step := by
  intro t u h
  exact div_lt_div_of_pos_right (sub_lt_sub_left (exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left h (neg_neg_of_pos (div_pos s.hk s.hb)))) 1) s.hk

theorem at_timeConstant : s.step s.timeConstant = (1 - exp (-1)) / s.k := by
  unfold step timeConstant
  rw [show -(s.k / s.b) * (s.b / s.k) = -1 by field_simp [s.hk.ne', s.hb.ne']]

/-- First crossing of the fraction 1-exp(-1) of the steady displacement. -/
theorem threshold_iff (t : ℝ) :
    (1 - exp (-1)) / s.k ≤ s.step t ↔ s.timeConstant ≤ t := by
  rw [← s.at_timeConstant, s.step_increasing.le_iff_le]

def stored (t : ℝ) := s.k * s.step t ^ 2 / 2
def loss (t : ℝ) := s.b * s.speed t ^ 2
def dissipated (T : ℝ) := ∫ t in (0:ℝ)..T, s.loss t

/-- Unit force means work rate equals speed. -/
theorem power_balance (t : ℝ) :
    HasDerivAt s.stored (s.speed t - s.loss t) t ∧ 0 < s.loss t := by
  constructor
  · apply ((((s.step_derivative t).pow 2).const_mul s.k).div_const 2).congr_deriv
    have forceLaw := s.step_force t
    unfold force at forceLaw
    unfold loss
    push_cast
    linear_combination s.speed t * forceLaw
  · exact mul_pos s.hb (pow_pos (div_pos (exp_pos _) s.hb) _)

theorem work_balance (T : ℝ) : s.stored T + s.dissipated T = s.step T := by
  have d (t : ℝ) : HasDerivAt (fun u => s.step u - s.stored u) (s.loss t) t := by
    apply ((s.step_derivative t).sub (s.power_balance t).1).congr_deriv
    ring
  have cont : Continuous s.loss := by unfold loss speed; fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => d t) (cont.intervalIntegrable _ _)
  have init : s.stored 0 = 0 := by simp [stored, step_initial]
  unfold dissipated
  rw [eq, init, step_initial]
  ring

theorem dissipated_limit : Tendsto s.dissipated atTop (𝓝 (1 / (2 * s.k))) := by
  have eq : s.dissipated = fun t => s.step t - s.k * s.step t ^ 2 / 2 := by
    funext t
    exact eq_sub_of_add_eq' (s.work_balance t)
  rw [eq, show 1 / (2 * s.k) = 1 / s.k - s.k * (1 / s.k)^2 / 2 by
    field_simp [s.hk.ne']; ring]
  exact s.step_limit.sub (((s.step_limit.pow 2).const_mul s.k).div_const 2)

theorem dissipated_exact (T : ℝ) :
    s.dissipated T = (1 - exp (-(s.k / s.b) * T)^2) / (2 * s.k) := by
  rw [eq_sub_of_add_eq' (s.work_balance T)]
  unfold stored step
  field_simp [s.hk.ne']
  ring

/-- Under the same unit force, time constant times initial dissipation
rate is the static compliance. -/
theorem time_loss : s.timeConstant * s.loss 0 = 1 / s.k := by
  simp only [timeConstant, loss, speed, mul_zero, exp_zero]
  field_simp [s.hk.ne', s.hb.ne']

def fast : Spring := ⟨1, 1, by norm_num, by norm_num⟩
def slow : Spring := ⟨1, 10, by norm_num, by norm_num⟩

theorem same_static_different_times :
    fast.staticLaw = slow.staticLaw ∧ fast.timeConstant = 1 ∧ slow.timeConstant = 10 ∧
    (∀ t, 1 - exp (-1) ≤ fast.step t ↔ 1 ≤ t) ∧
    (∀ t, 1 - exp (-1) ≤ slow.step t ↔ 10 ≤ t) := by
  refine ⟨by funext x; rw [static_eq, static_eq]; rfl, by norm_num [fast, timeConstant], by norm_num [slow, timeConstant],
    fun t => ?_, fun t => ?_⟩
  · simpa only [fast, timeConstant, div_one] using fast.threshold_iff t
  · simpa only [slow, timeConstant, div_one] using slow.threshold_iff t

theorem different_trajectories (t : ℝ) (ht : 0 < t) : slow.step t < fast.step t := by
  simp only [step, slow, fast, div_one]
  exact sub_lt_sub_left (exp_lt_exp.mpr (by linarith)) _

/-- At equal fractions of their respective response times, the trajectories
and dissipated energies coincide while the loss rates differ by a factor ten. -/
theorem rescaled_response (t : ℝ) :
    slow.step (10*t) = fast.step t ∧ slow.dissipated (10*t) = fast.dissipated t ∧
    slow.loss (10*t) = fast.loss t / 10 := by
  rw [dissipated_exact, dissipated_exact]
  simp only [step, loss, speed, slow, fast, div_one, true_and,
    show -(1 / 10 : ℝ) * (10*t) = -1 * t by ring]
  ring

theorem same_total_different_rates :
    fast.loss 0 = 1 ∧ slow.loss 0 = 1/10 ∧
    Tendsto fast.dissipated atTop (𝓝 (1/2)) ∧ Tendsto slow.dissipated atTop (𝓝 (1/2)) := by
  refine ⟨by norm_num [fast, loss, speed], by norm_num [slow, loss, speed], ?_, ?_⟩
  · simpa only [fast, mul_one] using fast.dissipated_limit
  · simpa only [slow, mul_one] using slow.dissipated_limit

end Spring
end TST.Stiffness
