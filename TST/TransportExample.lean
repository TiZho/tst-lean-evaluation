module

public import TST.GaussianMetrics
public import TST.GaussianJKOLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Chapter24
open GaussianJKO GaussianMetrics RelativeDissipation MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- §24.5. The second coordinate is the standard deviation. -/
def newScale : ℝ := (2 + Real.sqrt 7) / 3

theorem newScale_bounds : 1.548575 < newScale ∧ newScale < 1.548585 := by
  have l : 2.64575 < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 7 < 2.645752 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold newScale
  constructor <;> linarith

theorem step_parameters : nextMean 2 1 (1/2) = 4/3 ∧ nextScale 2 1 (1/2) = newScale := by
  norm_num [nextMean, nextScale, newScale]

theorem unique_step :
    normal (4/3) newScale ∈ domain ∧
    IsMinOn (energy 2 2 1 (1/2)) domain (normal (4/3) newScale) ∧
    ∀ q ∈ domain, IsMinOn (energy 2 2 1 (1/2)) domain q → q = normal (4/3) newScale := by
  simpa only [step, step_parameters.1, step_parameters.2] using
    exact_step 2 (b := 2) (σ := 1) (h := 1/2) (by norm_num) (by norm_num) (by norm_num)

theorem transport_budget :
    tension (normal (4/3) newScale) (normal 0 1) +
      Transport.squared 1 (normal (4/3) newScale) (normal 2 2) ≤
    tension (normal 2 2) (normal 0 1) := by
  have h := JKO.dissipation (fun r => tension r (normal 0 1)) (Transport.squared 1) (1/2)
    (Transport.squared_self 1 (normal 2 2))
    (show normal 2 2 ∈ domain from ⟨inferInstance, normal_moment _ _⟩) unique_step.2.1
  have den : (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  simpa only [den, div_one] using h

theorem strict_drop :
    tension (normal (4/3) newScale) (normal 0 1) < tension (normal 2 2) (normal 0 1) := by
  have fin := step_finite 2 (b := 2) (σ := 1) (h := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [step, step_parameters.1, step_parameters.2] at fin
  have pos : 0 < Transport.squared 1 (normal (4/3) newScale) (normal 2 2) := by
    rw [wasserstein_sq _ _ (by linarith [newScale_bounds.1]) (by norm_num), ENNReal.ofReal_pos]
    linarith [sq_nonneg (newScale - 2)]
  by_contra! h
  have le := transport_budget.trans h
  exact pos.not_ge ((ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mp fin).1).mp
    (le.trans_eq (add_zero _).symm))

def pathMean (t : ℝ) := 2 + t * (4/3 - 2)
def pathScale (t : ℝ) := 2 + t * (newScale - 2)

private theorem scale_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < pathScale t := by
  unfold pathScale
  nlinarith [ht.1, ht.2, newScale_bounds.1]

theorem path_endpoints :
    normal (pathMean 0) (pathScale 0) = normal 2 2 ∧
    normal (pathMean 1) (pathScale 1) = normal (4/3) newScale := by
  simp [pathMean, pathScale]

/-- At each time the sample is the affine interpolation with the same noise. -/
theorem shared_noise (t z : ℝ) :
    sample (pathMean t) (pathScale t) z 0 =
      (1-t) * sample 2 2 z 0 + t * sample (4/3) newScale z 0 := by
  change pathMean t + pathScale t*z = (1-t) * (2+2*z) + t * (4/3+newScale*z)
  unfold pathMean pathScale
  ring

theorem optimal_interpolation {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∫⁻ z, ENNReal.ofReal (GaussianFlow.quad 1
      (sample (pathMean u) (pathScale u) z - sample (pathMean v) (pathScale v) z))
      ∂gaussianReal 0 1) =
    Transport.squared 1 (normal (pathMean u) (pathScale u)) (normal (pathMean v) (pathScale v)) := by
  rw [common_sample_cost _ _ (scale_pos hu) (scale_pos hv),
    wasserstein_sq _ _ (scale_pos hu) (scale_pos hv)]

theorem constant_speed {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Transport.squared 1 (normal (pathMean u) (pathScale u)) (normal (pathMean v) (pathScale v)) =
    ENNReal.ofReal ((u-v)^2) * Transport.squared 1 (normal (4/3) newScale) (normal 2 2) := by
  rw [wasserstein_sq _ _ (scale_pos hu) (scale_pos hv),
    wasserstein_sq _ _ (by linarith [newScale_bounds.1]) (by norm_num),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  unfold pathMean pathScale
  ring

theorem continuous_flow (t : ℝ) : meanCurve 2 1 t = 2 * Real.exp (-t) ∧
    varianceCurve 2 1 t = 1 + 3 * Real.exp (-2*t) := by
  norm_num [meanCurve, varianceCurve]

theorem step_differs_from_flow : meanCurve 2 1 (1/2) < nextMean 2 1 (1/2) := by
  rw [(continuous_flow _).1, step_parameters.1, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ)/2 ≠ 0)]

end TST.Chapter24
