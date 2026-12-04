module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.ConditionalResponse
open MeasureTheory Filter Set
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y]
variable (μ : Measure Y) (H dH : ℝ → Y → ℝ)

def moment (f : Y → ℝ) (x : ℝ) := ∫ y, f y * Real.exp (-H x y) ∂μ

def partition (x : ℝ) := moment μ H (fun _ => 1) x

def mean (f : Y → ℝ) (x : ℝ) := moment μ H f x / partition μ H x

/-- La moyenne normalisée est l'intégrale sous la mesure de densité exp(−H)/Z. -/
theorem mean_eq_integral (f : Y → ℝ) (x : ℝ) :
    mean μ H f x = ∫ y, f y ∂(μ.tilted (fun y => -H x y)) := by
  rw [integral_tilted, mean, moment, partition, moment, ← integral_div]
  simp only [one_mul, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- Conditions locales de domination pour dériver un moment non normalisé.
Le paramètre réel parcourt la direction de la coordonnée observée. -/
structure Dominated (f : Y → ℝ) (x : ℝ) : Prop where
  measurable : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (fun y => f y * Real.exp (-H t y)) μ
  integrable : Integrable (fun y => f y * Real.exp (-H x y)) μ
  derivative_measurable : AEStronglyMeasurable (fun y => -(f y * dH x y * Real.exp (-H x y))) μ
  local_bound : ∃ s ∈ 𝓝 x, ∃ bound : Y → ℝ, Integrable bound μ ∧
    ∀ᵐ y ∂μ, ∀ t ∈ s, HasDerivAt (fun u => H u y) (dH t y) t ∧
      ‖-(f y * dH t y * Real.exp (-H t y))‖ ≤ bound y

theorem moment_derivative {f : Y → ℝ} {x : ℝ} (h : Dominated μ H dH f x) :
    HasDerivAt (moment μ H f) (-moment μ H (fun y => f y * dH x y) x) x := by
  obtain ⟨s, hs, bound, hb, hloc⟩ := h.local_bound
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => f y * Real.exp (-H t y))
    (F' := fun t y => -(f y * dH t y * Real.exp (-H t y)))
    hs h.measurable h.integrable h.derivative_measurable
    (hloc.mono fun y hy t ht => (hy t ht).2) hb
    (hloc.mono fun y hy t ht => by
      convert (((hy t ht).1.neg.exp).const_mul (f y)) using 1
      simp only [Pi.neg_apply]
      ring)
  change HasDerivAt (fun t => ∫ y, f y * Real.exp (-H t y) ∂μ) _ x
  simpa [moment, integral_neg] using der.2

/-- 15.5. Score de la densité conditionnelle et réponse de la moyenne.
La covariance est écrite E[f dH] − E[f] E[dH]. -/
theorem conditional_response {f : Y → ℝ} {x : ℝ}
    (mass : Dominated μ H dH (fun _ => 1) x) (weighted : Dominated μ H dH f x)
    (positive : 0 < partition μ H x) :
    (∀ y, HasDerivAt (fun t => H t y) (dH x y) x →
      HasDerivAt (fun t => Real.log (Real.exp (-H t y) / partition μ H t))
        (-dH x y + mean μ H (dH x) x) x) ∧
    HasDerivAt (mean μ H f)
      (-(mean μ H (fun y => f y * dH x y) x - mean μ H f x * mean μ H (dH x) x)) x := by
  have dz : HasDerivAt (partition μ H) (-moment μ H (dH x) x) x := by
    change HasDerivAt (moment μ H (fun _ => 1)) _ x
    simpa using moment_derivative μ H dH mass
  constructor
  · intro y hy
    have eqn : (fun t => Real.log (Real.exp (-H t y) / partition μ H t)) =ᶠ[𝓝 x]
        fun t => -H t y - Real.log (partition μ H t) := by
      filter_upwards [dz.continuousAt.eventually_ne positive.ne'] with t ht
      rw [Real.log_div (Real.exp_ne_zero _) ht, Real.log_exp]
    apply HasDerivAt.congr_of_eventuallyEq _ eqn
    convert hy.neg.sub (dz.log positive.ne') using 1
    simp [mean, neg_div]
  · convert (moment_derivative μ H dH weighted).div dz positive.ne' using 1
    · rfl
    · unfold mean
      field_simp [positive.ne']
      ring

/-- Lorsque les deux observables ont un second moment, la réponse est la
covariance de mathlib sous la probabilité conditionnelle normalisée. -/
theorem mean_derivative_covariance [NeZero μ] {f : Y → ℝ} {x : ℝ}
    (mass : Dominated μ H dH (fun _ => 1) x) (weighted : Dominated μ H dH f x)
    (hf : MemLp f 2 (μ.tilted (fun y => -H x y)))
    (hd : MemLp (dH x) 2 (μ.tilted (fun y => -H x y))) :
    HasDerivAt (mean μ H f) (-ProbabilityTheory.covariance f (dH x) (μ.tilted (fun y => -H x y))) x := by
  have int : Integrable (fun y => Real.exp (-H x y)) μ := by simpa using mass.integrable
  let _ := isProbabilityMeasure_tilted (f := fun y => -H x y) int
  have pos : 0 < partition μ H x := by simpa [partition, moment] using integral_exp_pos int
  have response := (conditional_response μ H dH mass weighted pos).2
  rw [ProbabilityTheory.covariance_eq_sub hf hd]
  simpa only [mean_eq_integral, Pi.mul_apply] using response

end TST.ConditionalResponse
