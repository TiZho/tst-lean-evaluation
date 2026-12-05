module

public import TSTGaussian
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace TST.LocationFisher
open MeasureTheory GaussianModel
open scoped RealInnerProductSpace
variable {d : ℕ}


/-- g is the log density in the observed coordinates. -/
def score (g : Space d → ℝ) (v x : Space d) := -(fderiv ℝ g x v)
def moment (g f : Space d → ℝ) := ∫ x, Real.exp (g x) * f x

theorem location_score {g : Space d → ℝ} (hg : Differentiable ℝ g) (x θ v : Space d) :
    fderiv ℝ (fun t => g (x - t)) θ v = score g v (x - θ) := by
  have h := (hg (x-θ)).hasFDerivAt.comp θ ((hasFDerivAt_id θ).const_sub x)
  simpa [Function.comp_def, score] using DFunLike.congr_fun h.fderiv v

/-- Vanishing of the integrated directional derivative is the boundary hypothesis.
The test function may be constant, a score component, or a centered coordinate. -/
theorem integration_by_parts {g f : Space d → ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (v : Space d)
    (boundary : (∫ x, fderiv ℝ (fun y => Real.exp (g y) * f y) x v) = 0)
    (i₁ : Integrable (fun x => Real.exp (g x) * (f x * score g v x)))
    (i₂ : Integrable (fun x => Real.exp (g x) * fderiv ℝ f x v)) :
    moment g (fun x => f x * score g v x) = moment g (fun x => fderiv ℝ f x v) := by
  have deriv (x : Space d) : fderiv ℝ (fun y => Real.exp (g y) * f y) x v =
      Real.exp (g x) * fderiv ℝ f x v - Real.exp (g x) * (f x * score g v x) := by
    have h := ((hg x).hasFDerivAt.exp.mul (hf x).hasFDerivAt).fderiv
    simp only [Pi.mul_def] at h
    rw [h]
    simp [score, smul_eq_mul]
    ring
  simp_rw [deriv] at boundary
  rw [integral_sub i₂ i₁] at boundary
  exact (sub_eq_zero.mp boundary).symm

theorem centered {g : Space d → ℝ} (hg : Differentiable ℝ g) (v : Space d)
    (boundary : (∫ x, fderiv ℝ (fun y => Real.exp (g y)) x v) = 0)
    (hi : Integrable (fun x => Real.exp (g x) * score g v x)) :
    moment g (score g v) = 0 := by
  simpa [moment] using integration_by_parts (f := fun _ => 1) hg (by fun_prop) v
    (by simpa using boundary) (by simpa using hi) (by simp)

theorem mean_stiffness {g : Space d → ℝ} (hg : ContDiff ℝ 2 g) (u v : Space d)
    (boundary : (∫ x, fderiv ℝ (fun y => Real.exp (g y) * score g u y) x v) = 0)
    (i₁ : Integrable (fun x => Real.exp (g x) * (score g u x * score g v x)))
    (i₂ : Integrable (fun x => Real.exp (g x) * fderiv ℝ (score g u) x v)) :
    moment g (fun x => score g u x * score g v x) =
      moment g (fun x => fderiv ℝ (score g u) x v) := by
  have h : ContDiff ℝ 1 (score g u) :=
    ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const).neg
  exact integration_by_parts (hg.differentiable (by decide)) (h.differentiable one_ne_zero)
    v boundary i₁ i₂

variable (L : Space d ≃L[ℝ] Space d) (μ : Space d)
def linearScore (v x : Space d) := ⟪L.symm v, L.symm (x - μ)⟫

private theorem linear_deriv (v x : Space d) :
    HasFDerivAt (linearScore L μ v)
      ((innerSL ℝ (L.symm v)).comp L.symm.toContinuousLinearMap) x := by
  unfold linearScore
  simpa only [innerSL_apply_apply, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
    (innerSL ℝ (L.symm v)).hasFDerivAt.comp x
      (L.symm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ))

private theorem potential_deriv (x v : Space d) :
    fderiv ℝ (potential L μ) x v = linearScore L μ v x := by
  rw [(geometry L μ x).2.1.hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual_apply_apply, precision, linearScore,
    ContinuousLinearMap.adjoint_inner_left, inner_sub_right, real_inner_comm]

/-- Covariance is expressed in whitened coordinates, with Σ = L Lᵀ.
The cross moment follows from the boundary condition, rather than being assumed. -/
structure Moments (g : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  normalized : moment g (fun _ => 1) = 1
  centered_mean : ∀ v, moment g (linearScore L μ v) = 0
  covariance : ∀ v, moment g (fun x => (linearScore L μ v x)^2) = ‖L.symm v‖^2
  score_sq : ∀ v, Integrable (fun x => Real.exp (g x) * (score g v x)^2)
  linear_sq : ∀ v, Integrable (fun x => Real.exp (g x) * (linearScore L μ v x)^2)
  mixed : ∀ v, Integrable (fun x => Real.exp (g x) * (linearScore L μ v x * score g v x))
  density_int : Integrable (fun x => Real.exp (g x))
  boundary : ∀ v, (∫ x, fderiv ℝ (fun y => Real.exp (g y) * linearScore L μ v y) x v) = 0

theorem residual {g : Space d → ℝ} (h : Moments L μ g) (v : Space d) :
    moment g (fun x => (score g v x - linearScore L μ v x)^2) =
      moment g (fun x => (score g v x)^2) - ‖L.symm v‖^2 := by
  have der (x) : fderiv ℝ (linearScore L μ v) x v = ‖L.symm v‖^2 := by
    rw [(linear_deriv L μ v x).fderiv]
    simp
  have cross := integration_by_parts (h.smooth.differentiable (by decide))
    (fun x => (linear_deriv L μ v x).differentiableAt) v (h.boundary v) (h.mixed v)
    (by simpa only [der] using h.density_int.mul_const (‖L.symm v‖^2))
  have normed : (∫ x, Real.exp (g x)) = 1 := by simpa [moment] using h.normalized
  simp only [moment, der, integral_mul_const, normed, one_mul] at cross
  have cov := h.covariance v
  unfold moment at cov ⊢
  have expand (x) : Real.exp (g x) * (score g v x - linearScore L μ v x)^2 =
      Real.exp (g x) * (score g v x)^2 -
        2 * (Real.exp (g x) * (linearScore L μ v x * score g v x)) +
        Real.exp (g x) * (linearScore L μ v x)^2 := by ring
  simp_rw [expand]
  have intSub : Integrable (fun x => Real.exp (g x) * (score g v x)^2 - 2 * (Real.exp (g x) * (linearScore L μ v x * score g v x))) := (h.score_sq v).sub ((h.mixed v).const_mul 2)
  rw [integral_add intSub (h.linear_sq v),
    integral_sub (h.score_sq v) ((h.mixed v).const_mul 2), integral_const_mul, cross, cov]
  ring

theorem precision_quadratic (v : Space d) :
    ⟪v, precision L v⟫ = ‖L.symm v‖^2 := by
  simp [precision, ContinuousLinearMap.adjoint_inner_right]

theorem information_bound {g : Space d → ℝ} (h : Moments L μ g) (v : Space d) :
    ‖L.symm v‖^2 ≤ moment g (fun x => (score g v x)^2) := by
  apply sub_nonneg.mp
  rw [← residual L μ h]
  exact integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Equality in every direction characterizes the normalized Gaussian density. -/
theorem equality_iff_gaussian {g : Space d → ℝ} (h : Moments L μ g) :
    (∀ v, moment g (fun x => (score g v x)^2) = ‖L.symm v‖^2) ↔
      ∀ x, Real.exp (g x) = Real.exp (-potential L μ x) /
        ∫ y, Real.exp (-potential L μ y) := by
  let V := potential L μ
  have dV : Differentiable ℝ V := fun x => (geometry L μ x).2.1.differentiableAt
  have dg := h.smooth.differentiable (by decide)
  have atCenter : V μ = 0 := by simp [V, potential]
  constructor
  · intro equality
    have same (v x) : score g v x = linearScore L μ v x := by
      let F := fun z => Real.exp (g z) * (score g v z - linearScore L μ v z)^2
      have contScore : Continuous (score g v) :=
        ((h.smooth.continuous_fderiv (by decide)).clm_apply continuous_const).neg
      have contLin := continuous_iff_continuousAt.mpr fun z => (linear_deriv L μ v z).continuousAt
      have cont : Continuous F := (Real.continuous_exp.comp h.smooth.continuous).mul ((contScore.sub contLin).pow 2)
      have int : Integrable F := by
        apply (((h.score_sq v).sub ((h.mixed v).const_mul 2)).add (h.linear_sq v)).congr
        filter_upwards with z
        change Real.exp (g z) * (score g v z)^2 - 2 * (Real.exp (g z) *
          (linearScore L μ v z * score g v z)) + Real.exp (g z) * (linearScore L μ v z)^2 = _
        dsimp [F]
        ring
      have zeroInt : ∫ z, F z = 0 := (residual L μ h v).trans (sub_eq_zero.mpr (equality v))
      have aeZero := (integral_eq_zero_iff_of_nonneg (f := F)
        (fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) int).mp zeroInt
      have zero := congrFun ((cont.ae_eq_iff_eq volume continuous_zero).mp aeZero) x
      change Real.exp (g x) * (score g v x - linearScore L μ v x)^2 = 0 at zero
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (Real.exp_ne_zero _)))
    have deriv (x) : fderiv ℝ (fun z => g z + V z) x = 0 := by
      rw [fderiv_fun_add (dg x) (dV x)]
      ext1 v
      change fderiv ℝ g x v + fderiv ℝ (potential L μ) x v = 0
      rw [potential_deriv, ← same v x]
      exact add_neg_cancel _
    have form (x) : Real.exp (g x) = Real.exp (g μ) * Real.exp (-V x) := by
      have c := is_const_of_fderiv_eq_zero (dg.add dV) deriv x μ
      change g x + V x = g μ + V μ at c
      rw [atCenter] at c
      rw [← Real.exp_add]
      congr 1
      linarith
    have normed : (∫ x, Real.exp (g x)) = 1 := by simpa [moment] using h.normalized
    rw [integral_congr_ae (Filter.Eventually.of_forall form), integral_const_mul] at normed
    intro x
    change Real.exp (g x) = Real.exp (-V x) / _
    rw [form, eq_div_iff (show (∫ y, Real.exp (-V y)) ≠ 0 by intro z; simp [z] at normed)]
    linear_combination Real.exp (-V x) * normed
  · intro form
    let Z := ∫ y, Real.exp (-V y)
    have zpos : 0 < Z := by
      have e := form μ
      change Real.exp (g μ) = Real.exp (-V μ) / Z at e
      rw [atCenter, neg_zero, Real.exp_zero, one_div] at e
      exact inv_pos.mp (e ▸ Real.exp_pos _)
    have logForm : g = fun x => -V x - Real.log Z := by
      funext x
      have e := congrArg Real.log (form x)
      change Real.log (Real.exp (g x)) = Real.log (Real.exp (-V x) / Z) at e
      simpa only [Real.log_div (Real.exp_ne_zero _) zpos.ne', Real.log_exp] using e
    intro v
    have same (x) : score g v x = linearScore L μ v x := by
      unfold score
      rw [logForm, fderiv_sub_const, fderiv_fun_neg]
      simpa [V] using potential_deriv L μ x v
    simpa only [same] using h.covariance v

end TST.LocationFisher
