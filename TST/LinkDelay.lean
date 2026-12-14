module

public import TST.ScaleCovariance

@[expose] public section
noncomputable section
namespace TST.Interaction
open MeasureTheory

/-- Inputs include their history before the initial time. -/
def delayed (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (t - τ)

def flux (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) := b * u (a * t)

variable {a b τ σ : ℝ}

/-- 35.6. A zero amplitude erases all delay information. -/
theorem delay_transport (ha : 0 < a) :
    (∀ u, delayed σ (flux a b u) = flux a b (delayed τ u)) ↔
      b = 0 ∨ σ = τ / a := by
  constructor
  · intro h
    by_cases zero : b = 0
    · exact Or.inl zero
    have eq := congrFun (h (fun t => t)) 0
    simp only [delayed, flux, zero_sub, mul_zero, mul_neg] at eq
    right
    rw [eq_div_iff ha.ne']
    rw [mul_comm]
    exact mul_left_cancel₀ zero (neg_injective eq)
  · rintro (rfl | rfl) u
    · funext t
      simp [flux, delayed]
    · funext t
      rw [delayed, flux, flux, delayed, mul_sub, mul_div_cancel₀ _ ha.ne']

theorem delay_iff (ha : 0 < a) (hb : b ≠ 0) :
    (∀ u, delayed σ (flux a b u) = flux a b (delayed τ u)) ↔ σ = τ / a := by
  rw [delay_transport ha, or_iff_right hb]

theorem delay_error (hb : b ≠ 0) {u : ℝ → ℝ} {L : ℝ}
    (lip : ∀ s t, |u s - u t| ≤ L * |s - t|) (a τ σ t : ℝ) :
    |delayed σ (flux a b u) t / b - delayed τ u (a * t)| ≤ L * |a * σ - τ| := by
  rw [delayed, flux, delayed, mul_div_cancel_left₀ _ hb]
  apply (lip _ _).trans_eq
  rw [show a * (t - σ) - (a * t - τ) = -(a * σ - τ) by ring, abs_neg]

def pipeStock (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) := ∫ s in (t - τ)..t, u s

theorem pipe_balance {u : ℝ → ℝ} (cont : Continuous u) (τ t : ℝ) :
    HasDerivAt (pipeStock τ u) (u t - delayed τ u t) t := by
  let F (r : ℝ) := ∫ s in (0 : ℝ)..r, u s
  have diff (r : ℝ) : HasDerivAt F (u r) r :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have eq : pipeStock τ u = fun r => F r - F (r - τ) := by
    funext r
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)
  rw [eq]
  simpa only [Function.comp_def, mul_one, delayed] using!
    (diff t).sub ((diff (t - τ)).comp t ((hasDerivAt_id' t).sub_const τ))

theorem pipe_scaling (ha : 0 < a) (b τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    pipeStock (τ / a) (flux a b u) t = b / a * pipeStock τ u (a * t) := by
  unfold pipeStock flux
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left u ha.ne',
    mul_sub, mul_div_cancel₀ _ ha.ne', smul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem pipe_load (ha : 0 < a) (hb : 0 < b) (τ C : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    pipeStock (τ / a) (flux a b u) t / (b / a * C) = pipeStock τ u (a * t) / C := by
  rw [pipe_scaling ha, mul_div_mul_left _ _ (div_pos hb ha).ne']

end TST.Interaction
