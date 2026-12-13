module

public import TST.ParametricFisher
public import TST.CurrentVariation

@[expose] public section
noncomputable section
namespace TST.NaturalGradient
open GaussianModel Langevin ParametricFisher Matrix Set
open GaussianFlow (quad)
open Transport (op quad_nonneg)
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal

variable {d : ℕ} {I : Type*} [Fintype I]
local notation "E" => Space d
local notation "M" => Matrix (Fin d) (Fin d) ℝ

variable {p : Space d → I → ℝ} {U : Set (Space d)} {L : Space d → ℝ} {x y : Space d}
  {φ : Space d → Space d} {B G : Matrix (Fin d) (Fin d) ℝ}

/-- The natural gradient for the finite experiment of 23.1. -/
def natural (p : E → I → ℝ) (L : E → ℝ) (x : E) :=
  op (fisher p x)⁻¹ (gradient L x)

def field (p : E → I → ℝ) (L : E → ℝ) (x : E) := -natural p L x

/-- Theorem 23.2 at a time where the solution is defined. -/
theorem descent {θ : ℝ → E} {t : ℝ} (pos : (fisher p (θ t)).PosDef)
    (dl : DifferentiableAt ℝ L (θ t)) (flow : HasDerivAt θ (field p L (θ t)) t) :
    HasDerivAt (L ∘ θ) (-quad (fisher p (θ t))⁻¹ (gradient L (θ t))) t ∧
    deriv (L ∘ θ) t ≤ 0 := by
  have rate : HasDerivAt (L ∘ θ) (-quad (fisher p (θ t))⁻¹ (gradient L (θ t))) t := by
    apply (dl.hasFDerivAt.comp_hasDerivAt t flow).congr_deriv
    rw [← inner_gradient_left, field, inner_neg_right]
    rfl
  exact ⟨rate, rate.deriv.trans_le (neg_nonpos.mpr (quad_nonneg _ pos.inv.posSemidef _))⟩

theorem stationary_iff {θ : ℝ → E} {t : ℝ} (pos : (fisher p (θ t)).PosDef)
    (dl : DifferentiableAt ℝ L (θ t)) (flow : HasDerivAt θ (field p L (θ t)) t) :
    deriv (L ∘ θ) t = 0 ↔ gradient L (θ t) = 0 := by
  rw [(descent pos dl flow).1.deriv, neg_eq_zero, CurrentVariation.quad_zero_iff pos.inv]

theorem objective_antitone {θ : ℝ → E} {s : Set ℝ} (cs : Convex ℝ s)
    (pos : ∀ t ∈ s, (fisher p (θ t)).PosDef) (dl : ∀ t ∈ s, DifferentiableAt ℝ L (θ t))
    (flow : ∀ t ∈ s, HasDerivAt θ (field p L (θ t)) t) : AntitoneOn (L ∘ θ) s := by
  have rate (t) (ht : t ∈ s) := descent (pos t ht) (dl t ht) (flow t ht)
  exact antitoneOn_of_deriv_nonpos cs
    (fun t ht => (rate t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (rate t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (rate t (interior_subset ht)).2)

private theorem transpose_op (B : M) : op Bᵀ = (op B).adjoint := by
  simpa only [op, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ContinuousLinearMap.star_eq_adjoint] using
    map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) B

/-- B represents the derivative at y. The map itself may be nonlinear. -/
theorem gradient_comp (dφ : HasFDerivAt φ (op B) y) (dl : DifferentiableAt ℝ L (φ y)) :
    gradient (L ∘ φ) y = op Bᵀ (gradient L (φ y)) := by
  apply ext_inner_right ℝ
  intro v
  rw [transpose_op, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    inner_gradient_left, (dl.hasFDerivAt.comp y dφ).fderiv]
  rfl

theorem score_comp (r : Regular p U) (hy : φ y ∈ U) (dφ : HasFDerivAt φ (op B) y) (i : I) :
    gradient (logMass (p ∘ φ) i) y = op Bᵀ (gradient (logMass p i) (φ y)) :=
  gradient_comp dφ ((log_smooth r hy i).differentiableAt (by decide))

theorem metric_comp (r : Regular p U) (hy : φ y ∈ U) (dφ : HasFDerivAt φ (op B) y)
    (u v : E) :
    metric (p ∘ φ) y u v = metric p (φ y) (op B u) (op B v) := by
  have eq (i : I) : score (p ∘ φ) y i = (score p (φ y) i).comp (op B) :=
    (((log_smooth r hy i).differentiableAt (by decide)).hasFDerivAt.comp y dφ).fderiv
  simp only [metric, eq, ContinuousLinearMap.comp_apply, Function.comp_apply]

private theorem entry (G : M) (i j : Fin d) : ⟪coord i, op G (coord j)⟫ = G i j := by
  simp [coord, EuclideanSpace.inner_single_left, op, ofLp_toEuclideanCLM, mulVec, dotProduct]

theorem fisher_comp (r : Regular p U) (hy : φ y ∈ U) (dφ : HasFDerivAt φ (op B) y) :
    fisher (p ∘ φ) y = Bᵀ * fisher p (φ y) * B := by
  ext i j
  change metric (p ∘ φ) y (coord i) (coord j) = _
  rw [metric_comp r hy dφ, ← matrix_form, ← inner_toEuclideanCLM, ← entry (Bᵀ * fisher p (φ y) * B) i j]
  simp only [op, map_mul, mul_apply_eq_comp]
  have tr := transpose_op B
  unfold op at tr
  rw [tr, ContinuousLinearMap.adjoint_inner_right]

theorem fisher_comp_pos (r : Regular p U) (hy : φ y ∈ U) (dφ : HasFDerivAt φ (op B) y)
    (unit : IsUnit B.det) (pos : (fisher p (φ y)).PosDef) :
    (fisher (p ∘ φ) y).PosDef := by
  rw [fisher_comp r hy dφ]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det B).mpr unit))

theorem inverse_comp (G : M) (unit : IsUnit B.det) :
    B * (Bᵀ * G * B)⁻¹ * Bᵀ = G⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ unit,
    nonsing_inv_mul_cancel_right _ _ (by rwa [det_transpose])]

/-- Theorem 23.2. The Jacobian pushes the transformed natural field to
the original one. Only the derivative at the current point is needed. -/
theorem field_comp (r : Regular p U) (hy : φ y ∈ U) (dφ : HasFDerivAt φ (op B) y)
    (unit : IsUnit B.det) (dl : DifferentiableAt ℝ L (φ y)) :
    op B (field (p ∘ φ) (L ∘ φ) y) = field p L (φ y) := by
  simp only [field, natural, gradient_comp dφ dl, fisher_comp r hy dφ, map_neg]
  change -((op B * op (Bᵀ * fisher p (φ y) * B)⁻¹ * op Bᵀ) (gradient L (φ y))) = _
  unfold op
  rw [← map_mul, ← map_mul, inverse_comp _ unit]

theorem flow_comp {η : ℝ → E} {t : ℝ} (r : Regular p U) (hy : φ (η t) ∈ U)
    (dφ : HasFDerivAt φ (op B) (η t)) (unit : IsUnit B.det)
    (dl : DifferentiableAt ℝ L (φ (η t))) (pos : (fisher p (φ (η t))).PosDef)
    (flow : HasDerivAt η (field (p ∘ φ) (L ∘ φ) (η t)) t) :
    HasDerivAt (φ ∘ η) (field p L (φ (η t))) t ∧
      deriv (L ∘ (φ ∘ η)) t ≤ 0 := by
  have pushed := (dφ.comp_hasDerivAt t flow).congr_deriv (field_comp r hy dφ unit dl)
  exact ⟨pushed, (descent pos dl pushed).2⟩

section ExplicitStep
variable {β : ℝ≥0} {h m : ℝ}

/-- Descent lemma along a single line segment. No regularity of the
gradient is required away from this segment. -/
theorem segment_bound (v : E)
    (dl : ∀ z ∈ segment ℝ x (x+v), DifferentiableAt ℝ L z)
    (lip : LipschitzOnWith β (gradient L) (segment ℝ x (x+v))) :
    L (x+v) - L x ≤ ⟪gradient L x, v⟫ + β/2 * ‖v‖^2 := by
  let path (t : ℝ) := x + t • v
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : path t ∈ segment ℝ x (x+v) := by
    rw [segment_eq_image']
    exact ⟨t, ht, by simp [path]⟩
  let c := ⟪gradient L x, v⟫
  let k := (β:ℝ)/2 * ‖v‖^2
  let R (t : ℝ) := L (path t) - t*c - t^2*k
  let D (t : ℝ) := ⟪gradient L (path t), v⟫ - c - 2*t*k
  have rate (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt R (D t) t := by
    have d : HasDerivAt path v t := by
      simpa [path] using ((hasDerivAt_id t).smul_const v).const_add x
    have e := (dl _ (inside t ht)).hasFDerivAt.comp_hasDerivAt t d
    apply ((e.sub ((hasDerivAt_id' t).mul_const c)).sub
      (((hasDerivAt_id' t).pow 2).mul_const k)).congr_deriv
    simp [D, inner_gradient_left]
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope R D zero_lt_one
    (fun s hs => (rate s hs).continuousAt.continuousWithinAt)
    (fun s hs => rate s (Ioo_subset_Icc_self hs))
  have norm := lip.dist_le_mul _ (inside t (Ioo_subset_Icc_self ht)) _
    (left_mem_segment ℝ x (x+v))
  rw [dist_eq_norm, dist_eq_norm, show path t - x = t • v by simp [path],
    norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at norm
  have upper : ⟪gradient L (path t) - gradient L x, v⟫ ≤ 2*t*k := by
    calc
      _ ≤ ‖gradient L (path t) - gradient L x‖ * ‖v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (β:ℝ) * (t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right norm (norm_nonneg _)
      _ = _ := by unfold k; ring
  rw [inner_sub_left] at upper
  have nonpos : D t ≤ 0 := by unfold D c; linarith
  rw [eq] at nonpos
  simp [R, path, c, k] at nonpos
  rw [inner_gradient_left]
  linarith

/-- Proposition 23.3, quantitative bound at the current Fisher matrix. -/
theorem step_bound (h : ℝ)
    (dl : ∀ z ∈ segment ℝ x (x - h • natural p L x), DifferentiableAt ℝ L z)
    (lip : LipschitzOnWith β (gradient L) (segment ℝ x (x - h • natural p L x))) :
    L (x - h • natural p L x) - L x ≤
      -h * quad (fisher p x)⁻¹ (gradient L x) + β/2 * h^2 * ‖natural p L x‖^2 := by
  rw [sub_eq_add_neg] at dl lip ⊢
  have est := segment_bound (x := x) (-(h • natural p L x)) dl lip
  rw [inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at est
  refine est.trans_eq ?_
  change -(h * quad (fisher p x)⁻¹ (gradient L x)) + _ = _
  ring

/-- The lower bound on the metric also proves its invertibility. -/
theorem pos_of_lower (hm : 0 < m) (lower : m • (1 : M) ≤ G) : G.PosDef := by
  have pos : (m • (1 : M)).PosDef := PosDef.one.smul hm
  simpa using pos.add_posSemidef (Matrix.le_iff.mp lower)

theorem direction_eq (pos : G.PosDef) (g : E) : op G (op G⁻¹ g) = g := by
  change (op G * op G⁻¹) g = g
  unfold op
  rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pos.isUnit), map_one]
  rfl

theorem direction_bound (hm : 0 < m) (lower : m • (1 : M) ≤ G) (g : E) :
    m * ‖op G⁻¹ g‖^2 ≤ quad G⁻¹ g := by
  let v := op G⁻¹ g
  have hv : op G v = g := direction_eq (pos_of_lower hm lower) g
  have diff : 0 ≤ ⟪v, op G v⟫ - m * ‖v‖^2 := by
    simpa [quad, op, inner_sub_right, real_inner_smul_right] using
      quad_nonneg _ (Matrix.le_iff.mp lower) v
  rw [hv, real_inner_comm] at diff
  exact sub_nonneg.mp diff

/-- Strict descent under the step-size condition of 23.3. All bounds
on the Fisher matrix are evaluated only at the starting point. -/
theorem strict_descent (hm : 0 < m) (lower : m • (1 : M) ≤ fisher p x)
    (ne : gradient L x ≠ 0) (hβ : 0 < β) (hh : 0 < h) (small : h < 2*m/(β:ℝ))
    (dl : ∀ z ∈ segment ℝ x (x - h • natural p L x), DifferentiableAt ℝ L z)
    (lip : LipschitzOnWith β (gradient L) (segment ℝ x (x - h • natural p L x))) :
    L (x - h • natural p L x) < L x := by
  have nz : natural p L x ≠ 0 := by
    intro hz
    have e : op (fisher p x) (natural p L x) = gradient L x :=
      direction_eq (pos_of_lower hm lower) _
    rw [hz, map_zero] at e
    exact ne e.symm
  have coeff : 0 < h * (m - (β:ℝ)/2 * h) :=
    mul_pos hh (by linarith [(lt_div_iff₀ (show 0 < (β:ℝ) from hβ)).mp small])
  have minor : m * ‖natural p L x‖^2 ≤ quad (fisher p x)⁻¹ (gradient L x) :=
    direction_bound hm lower _
  have gap := mul_pos coeff (sq_pos_of_pos (norm_pos_iff.mpr nz))
  apply sub_neg.mp
  apply lt_of_le_of_lt (step_bound h dl lip)
  linarith only [gap, mul_le_mul_of_nonneg_left minor hh.le]

end ExplicitStep
end TST.NaturalGradient
