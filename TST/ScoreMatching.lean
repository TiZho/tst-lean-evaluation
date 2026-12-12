module

public import TST.RelativeDissipation
public import TST.LangevinCompensation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
namespace TST.ScoreMatching
open GaussianModel (Space)
open Langevin RelativeDissipation MeasureTheory Filter Finset
open scoped RealInnerProductSpace Laplacian

variable {d : ℕ} {p : Space d → ℝ} {v : Space d → Space d}

/-- Tension has the opposite sign to the statistical score. Values on the
zero set of the density do not contribute to expectations under its law. -/
def tau (p : Space d → ℝ) (x : Space d) : Space d :=
  -gradient (fun y => Real.log (p y)) x

theorem tau_coordinate (p : Space d → ℝ) (x : Space d) (i : Fin d) :
    tau p x i = densityTension p x i := by
  simp [tau, gradient_coordinate, densityTension, scoreVector]

def divField (v : Space d → Space d) : Space d → ℝ :=
  divergence (fun i y => v y i)

def fluxDiv (p : Space d → ℝ) (v : Space d → Space d) : Space d → ℝ :=
  divergence (fun i y => p y * v y i)

/-- The density need not be strictly positive. At a zero it is at a minimum. -/
theorem weighted_tension (hp : ∀ y, 0 ≤ p y) {x : Space d} (dp : DifferentiableAt ℝ p x)
    (i : Fin d) : p x * tau p x i = -partialD i p x := by
  by_cases zero : p x = 0
  · have hm : IsLocalMin p x := Eventually.of_forall fun y => zero ▸ hp y
    simp [partialD, zero, hm.fderiv_eq_zero]
  rw [tau_coordinate]
  change p x * (-fderiv ℝ (fun y => Real.log (p y)) x (coord i)) = _
  rw [fderiv.log dp zero]
  simp [partialD, smul_eq_mul, zero]

/-- Pointwise product rule, before imposing any boundary condition. -/
theorem flux_identity (hp : ∀ y, 0 ≤ p y) {x : Space d} (dp : DifferentiableAt ℝ p x)
    (dv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x) :
    fluxDiv p v x = p x * divField v x - p x * ⟪v x, tau p x⟫ := by
  simp only [fluxDiv, divField, divergence, PiLp.inner_apply, Real.inner_apply, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have product : partialD i (fun y => p y * v y i) x =
      p x * partialD i (fun y => v y i) x + v x i * partialD i p x := by
    simp [partialD, fderiv_fun_mul dp (dv i)]
  rw [product, mul_left_comm (p x) (v x i), weighted_tension hp dp]
  ring

/-- All integrability assumptions use the data law except for the divergence
of the weighted field, which is integrated against Lebesgue measure. -/
structure Regular (p : Space d → ℝ) (v : Space d → Space d) : Prop where
  measurable : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  density_diff : ∀ᵐ x, DifferentiableAt ℝ p x
  field_diff : ∀ᵐ x, ∀ i, DifferentiableAt ℝ (fun y => v y i) x
  field_sq : Integrable (fun x => ‖v x‖ ^ 2) (law p)
  tension_sq : Integrable (fun x => ‖tau p x‖ ^ 2) (law p)
  div_int : Integrable (divField v) (law p)
  flux_int : Integrable (fluxDiv p v)

private theorem integrable_law_iff (h : Regular p v) (g : Space d → ℝ) :
    Integrable g (law p) ↔ Integrable (fun x => p x * g x) := by
  rw [law, integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, h.nonneg, smul_eq_mul]

/-- Integration by parts with the boundary contribution retained. -/
theorem cross_term (h : Regular p v) :
    Integrable (fun x => ⟪v x, tau p x⟫) (law p) ∧
    (∫ x, ⟪v x, tau p x⟫ ∂law p) =
      (∫ x, divField v x ∂law p) - ∫ x, fluxDiv p v x := by
  have prod : (fun x => p x * ⟪v x, tau p x⟫) =ᵐ[volume]
      (fun x => p x * divField v x - fluxDiv p v x) := by
    filter_upwards [h.density_diff, h.field_diff] with x dp dv
    rw [flux_identity h.nonneg dp dv, sub_sub_cancel]
  have hi := (integrable_law_iff h _).mp h.div_int
  refine ⟨(integrable_law_iff h _).mpr ((hi.sub h.flux_int).congr prod.symm), ?_⟩
  rw [integral_law h.measurable h.nonneg, integral_law h.measurable h.nonneg,
    integral_congr_ae prod, integral_sub hi h.flux_int]

/-- If the flux does not vanish, its integral must be added to the objective. -/
theorem matching_with_boundary (h : Regular p v) :
    (1/2 : ℝ) * (∫ x, ‖v x - tau p x‖ ^ 2 ∂law p) =
      (∫ x, (1/2 : ℝ) * ‖v x‖ ^ 2 - divField v x ∂law p) +
      (1/2 : ℝ) * (∫ x, ‖tau p x‖ ^ 2 ∂law p) + ∫ x, fluxDiv p v x := by
  obtain ⟨hi, eq⟩ := cross_term h
  simp only [norm_sub_sq_real]
  rw [integral_add (h.field_sq.sub' (hi.const_mul 2)) h.tension_sq,
    integral_sub h.field_sq (hi.const_mul 2), integral_const_mul, eq,
    integral_sub (h.field_sq.const_mul _) h.div_int, integral_const_mul]
  ring

/-- Theorem 16.10, in the tension convention τ = -∇ log p. -/
theorem score_matching (h : Regular p v) (boundary : (∫ x, fluxDiv p v x) = 0) :
    (1/2 : ℝ) * (∫ x, ‖v x - tau p x‖ ^ 2 ∂law p) =
      (∫ x, (1/2 : ℝ) * ‖v x‖ ^ 2 - divField v x ∂law p) +
      (1/2 : ℝ) * (∫ x, ‖tau p x‖ ^ 2 ∂law p) := by
  rw [matching_with_boundary h, boundary, add_zero]

/-- The lower bound is attained exactly when the candidate agrees with the
tension almost everywhere under the data law. -/
theorem objective_bound (h : Regular p v) (boundary : (∫ x, fluxDiv p v x) = 0) :
    let J := ∫ x, (1/2 : ℝ) * ‖v x‖ ^ 2 - divField v x ∂law p
    let C := (1/2 : ℝ) * (∫ x, ‖tau p x‖ ^ 2 ∂law p)
    (-C ≤ J) ∧ (J = -C ↔ v =ᵐ[law p] tau p) := by
  dsimp only
  have eq := score_matching h boundary
  have hi : Integrable (fun x => ‖v x - tau p x‖ ^ 2) (law p) := by
    simp only [norm_sub_sq_real]
    exact (h.field_sq.sub ((cross_term h).1.const_mul 2)).add h.tension_sq
  have nonneg : 0 ≤ (fun x => ‖v x - tau p x‖ ^ 2) := fun x => sq_nonneg _
  constructor
  · linarith [integral_nonneg nonneg (μ := law p)]
  · have zero : (∫ x, ‖v x - tau p x‖ ^ 2 ∂law p) = 0 ↔ v =ᵐ[law p] tau p := by
      rw [integral_eq_zero_iff_of_nonneg nonneg hi]
      simp [EventuallyEq, sub_eq_zero]
    rw [← zero]
    constructor <;> intro he <;> linarith

/-- For every positive scaling constant the tension of a Gibbs weight
is the same gradient, even before normalization. -/
theorem gibbs_tension (H : Space d → ℝ) {Z : ℝ} (pos : 0 < Z) :
    tau (density H Z) = gradient H := by
  have log_eq : (fun y => Real.log (density H Z y)) = fun y => Real.log Z⁻¹ + -H y := by
    funext y
    rw [density, Real.log_mul (inv_ne_zero pos.ne') (Real.exp_pos _).ne', Real.log_exp]
  funext x
  ext i
  simp [tau, gradient_coordinate, partialD, log_eq, fderiv_const_add, fderiv_fun_neg]

/-- Coordinate divergence of the gradient agrees with mathlib's Laplacian. -/
theorem div_gradient {H : Space d → ℝ} {x : Space d}
    (diff : ∀ i, DifferentiableAt ℝ (fun y => gradient H y i) x) :
    divField (gradient H) x = Δ H x := by
  have dg : DifferentiableAt ℝ (gradient H) x := differentiableAt_euclidean.mpr diff
  have df : DifferentiableAt ℝ (fderiv ℝ H) x := by
    rw [← toDual_comp_gradient]
    exact (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.differentiableAt.comp x dg
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  unfold divField divergence
  apply sum_congr rfl
  intro i _
  simp only [gradient_coordinate, partialD, iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply df (differentiableAt_const (c := coord i))]
  simp [coord]

/-- The variable part is expressed solely in terms of derivatives of H. -/
theorem gradient_matching {H : Space d → ℝ} (h : Regular p (gradient H))
    (boundary : (∫ x, fluxDiv p (gradient H) x) = 0) :
    (1/2 : ℝ) * (∫ x, ‖gradient H x - tau p x‖ ^ 2 ∂law p) =
      (∫ x, (1/2 : ℝ) * ‖gradient H x‖ ^ 2 - Δ H x ∂law p) +
      (1/2 : ℝ) * (∫ x, ‖tau p x‖ ^ 2 ∂law p) := by
  rw [score_matching h boundary]
  congr 1
  apply integral_congr_ae
  have ac : law p ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [ac.ae_le h.field_diff] with x hx
  rw [div_gradient hx]

end TST.ScoreMatching
