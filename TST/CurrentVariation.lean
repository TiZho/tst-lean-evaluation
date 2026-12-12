module

public import TST.RelativeDissipation
public import TST.Transport

@[expose] public section
noncomputable section
namespace TST.CurrentVariation
open GaussianModel GaussianFlow Langevin RelativeDissipation MeasureTheory Filter Matrix Finset
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ}

def flux (q : Space d → ℝ) (v : Space d → Space d) (i : Fin d) (x : Space d) :=
  q x * v x i

/-- The extra constant from differentiating q log(q/p) drops out
under integration by parts. -/
theorem flux_pairing (q p : Space d → ℝ) (v : Space d → Space d) (x : Space d) :
    pairing (fun y => logRatio q p y + 1) (flux q v) x =
      q x * ⟪gradient (logRatio q p) x, v x⟫ := by
  simp only [pairing, flux, PiLp.inner_apply, Real.inner_apply, gradient_coordinate,
    partialD, fderiv_add_const, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Local assumptions at t. Parts supplies integrability of the products
needed to eliminate boundary terms on the whole space. -/
structure RegularAt (q : ℝ → Space d → ℝ) (p : Space d → ℝ)
    (v : ℝ → Space d → Space d) (t : ℝ) (U : Set ℝ) : Prop where
  neighborhood : U ∈ 𝓝 t
  reference : Measurable p
  positive : ∀ x, 0 < p x
  normalized : IsProbabilityMeasure (law p)
  measurable : ∀ s ∈ U, Measurable (q s)
  density_pos : ∀ s ∈ U, ∀ x, 0 < q s x
  probability : ∀ s ∈ U, IsProbabilityMeasure (law (q s))
  finite : ∀ s ∈ U, tension (law (q s)) (law p) ≠ ∞
  continuity_eq : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun u => q u x)
    (-divergence (flux (q s) (v s)) x) s
  parts : Parts (fun x => logRatio (q t) p x + 1) (flux (q t) (v t))
  domination : ∃ bound : Space d → ℝ, Integrable bound ∧
    ∀ᵐ x ∂volume, ∀ s ∈ U, |(logRatio (q s) p x + 1) *
      (-divergence (flux (q s) (v s)) x)| ≤ bound x

variable {q : ℝ → Space d → ℝ} {p : Space d → ℝ}
    {v : ℝ → Space d → Space d} {t : ℝ} {U : Set ℝ}

/-- Proposition 22.5, first part. The differentiated functional is the
KL of the probability laws, finite on a neighborhood of t. -/
theorem variation (h : RegularAt q p v t U) :
    HasDerivAt (fun s => (tension (law (q s)) (law p)).toReal)
      (∫ x, q t x * ⟪gradient (logRatio (q t) p) x, v t x⟫) t := by
  have := h.normalized
  obtain ⟨bound, hi, dom⟩ := h.domination
  have der := flux_derivative h.reference h.positive q (fun s => flux (q s) (v s))
    h.neighborhood h.measurable h.density_pos h.probability h.finite h.continuity_eq
    h.parts bound hi dom
  apply der.congr_deriv
  simp only [mul_neg, integral_neg, h.parts.integral, neg_neg, flux_pairing]

variable {R : Matrix (Fin d) (Fin d) ℝ}

section Algebra
open Transport (op)

private theorem inverse_apply (pos : R.PosDef) (u : Space d) :
    op R⁻¹ (op R u) = u := by
  change (op R⁻¹ * op R) u = u
  unfold op
  rw [← map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp pos.isUnit), map_one]
  rfl

private theorem symmetric (pos : R.PosDef) (u w : Space d) :
    ⟪op R u, w⟫ = ⟪u, op R w⟫ := by
  have adj : (op R).adjoint = op R := by
    have starR : star R = R := pos.isHermitian.eq
    simpa only [op, starR, ContinuousLinearMap.star_eq_adjoint] using
      (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) R).symm
  rw [← ContinuousLinearMap.adjoint_inner_right, adj]

theorem quad_zero_iff (pos : R.PosDef) (u : Space d) : quad R u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra ne
    have hn : u.ofLp ≠ 0 := fun eq => ne (WithLp.ofLp_injective 2 eq)
    have hp : 0 < quad R u := by
      simpa [quad, inner_toEuclideanCLM] using pos.dotProduct_mulVec_pos hn
    exact hp.ne' h
  · rintro rfl
    simp [quad]

/-- Complete the square in the inverse mobility metric. -/
theorem complete_square (pos : R.PosDef) (a w : Space d) :
    ⟪a, w⟫ + (1/2 : ℝ) * quad R⁻¹ w =
      (1/2 : ℝ) * quad R⁻¹ (w + op R a) - (1/2 : ℝ) * quad R a := by
  have cross : ⟪op R a, op R⁻¹ w⟫ = ⟪a, w⟫ := by
    rw [← symmetric pos.inv, inverse_apply pos]
  change ⟪a, w⟫ + (1/2 : ℝ) * ⟪w, op R⁻¹ w⟫ =
    (1/2 : ℝ) * ⟪w + op R a, op R⁻¹ (w + op R a)⟫ - (1/2 : ℝ) * ⟪a, op R a⟫
  rw [map_add, inverse_apply pos, inner_add_left, inner_add_right, inner_add_right,
    cross, real_inner_comm a w, real_inner_comm a (op R a)]
  ring

end Algebra

section Optimization
open Transport (op)
variable {ρ : Space d → ℝ} {w : Space d → Space d}

def score (ρ p : Space d → ℝ) := gradient (logRatio ρ p)

def optimal (R : Matrix (Fin d) (Fin d) ℝ) (ρ p : Space d → ℝ) (x : Space d) :=
  -op R (score ρ p x)

def finiteCost (R : Matrix (Fin d) (Fin d) ℝ) (ρ : Space d → ℝ)
    (w : Space d → Space d) : Prop :=
  Measurable w ∧ Integrable (fun x => quad R⁻¹ (w x)) (law ρ)

def integrand (R : Matrix (Fin d) (Fin d) ℝ) (ρ p : Space d → ℝ)
    (w : Space d → Space d) (x : Space d) :=
  ⟪score ρ p x, w x⟫ + (1/2 : ℝ) * quad R⁻¹ (w x)

def objective (R : Matrix (Fin d) (Fin d) ℝ) (ρ p : Space d → ℝ)
    (w : Space d → Space d) := ∫ x, integrand R ρ p w x ∂law ρ

theorem objective_density (R : Matrix (Fin d) (Fin d) ℝ) (p : Space d → ℝ)
    (mρ : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x) (w : Space d → Space d) :
    objective R ρ p w =
      ∫ x, ρ x * (⟪gradient (logRatio ρ p) x, w x⟫ + (1/2 : ℝ) * quad R⁻¹ (w x)) :=
  integral_law mρ hρ _

theorem measurable_score (ρ p : Space d → ℝ) : Measurable (score ρ p) :=
  (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ (logRatio ρ p))

theorem optimal_cost (pos : R.PosDef) (ρ p : Space d → ℝ) (x : Space d) :
    quad R⁻¹ (optimal R ρ p x) = quad R (score ρ p x) := by
  let a := score ρ p x
  change ⟪-op R a, op R⁻¹ (-op R a)⟫ = ⟪a, op R a⟫
  rw [map_neg, inverse_apply pos, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]

theorem optimal_finite (pos : R.PosDef)
    (hi : Integrable (fun x => quad R (score ρ p x)) (law ρ)) :
    finiteCost R ρ (optimal R ρ p) := by
  refine ⟨((op R).continuous.measurable.comp (measurable_score ρ p)).neg, ?_⟩
  simp_rw [optimal_cost pos]
  exact hi

private theorem abs_cross (pos : R.PosDef) (a b : Space d) :
    |⟪a,b⟫| ≤ (1/2 : ℝ) * quad R⁻¹ b + (1/2 : ℝ) * quad R a := by
  have lower := complete_square pos a b
  have upper := complete_square pos a (-b)
  have neg : quad R⁻¹ (-b) = quad R⁻¹ b := by simp [quad]
  rw [inner_neg_right, neg] at upper
  exact abs_le.mpr ⟨by linarith [Transport.quad_nonneg _ pos.inv.posSemidef (b + op R a)],
    by linarith [Transport.quad_nonneg _ pos.inv.posSemidef (-b + op R a)]⟩

/-- Finite kinetic cost and finite relative Fisher information imply
integrability of the mixed term, even for nonsmooth competitors. -/
theorem integrable_objective (pos : R.PosDef)
    (hi : Integrable (fun x => quad R (score ρ p x)) (law ρ))
    (hw : finiteCost R ρ w) : Integrable (integrand R ρ p w) (law ρ) := by
  have cross : Integrable (fun x => ⟪score ρ p x, w x⟫) (law ρ) := by
    refine ((hw.2.const_mul (1/2 : ℝ)).add (hi.const_mul (1/2 : ℝ))).mono
      (continuous_inner.measurable.comp ((measurable_score ρ p).prodMk hw.1)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (abs_cross pos (score ρ p x) (w x)).trans (le_abs_self _)
  exact cross.add (hw.2.const_mul (1/2 : ℝ))

theorem gap_at (pos : R.PosDef) (ρ p : Space d → ℝ) (w : Space d → Space d) (x : Space d) :
    integrand R ρ p w x - integrand R ρ p (optimal R ρ p) x =
      (1/2 : ℝ) * quad R⁻¹ (w x - optimal R ρ p x) := by
  rw [integrand, integrand, complete_square pos, complete_square pos, optimal,
    neg_add_cancel, sub_neg_eq_add, show quad R⁻¹ 0 = 0 by simp [quad]]
  ring

/-- Exact excess cost, with no division by the density. -/
theorem objective_gap (pos : R.PosDef)
    (hi : Integrable (fun x => quad R (score ρ p x)) (law ρ))
    (hw : finiteCost R ρ w) :
    objective R ρ p w - objective R ρ p (optimal R ρ p) =
      ∫ x, (1/2 : ℝ) * quad R⁻¹ (w x - optimal R ρ p x) ∂law ρ := by
  rw [objective, objective, ← integral_sub (integrable_objective pos hi hw)
    (integrable_objective pos hi (optimal_finite pos hi))]
  exact integral_congr_ae (ae_of_all _ (gap_at pos ρ p w))

/-- Proposition 22.5, second part. All measurable finite-cost competitors
are allowed. Equality is exactly equality almost everywhere under q. -/
theorem minimization (pos : R.PosDef)
    (hi : Integrable (fun x => quad R (score ρ p x)) (law ρ)) :
    finiteCost R ρ (optimal R ρ p) ∧
    ∀ w, finiteCost R ρ w →
      objective R ρ p (optimal R ρ p) ≤ objective R ρ p w ∧
      (objective R ρ p w = objective R ρ p (optimal R ρ p) ↔
        w =ᵐ[law ρ] optimal R ρ p) := by
  have ok := optimal_finite pos hi
  refine ⟨ok, fun w hw => ?_⟩
  let gap x := (1/2 : ℝ) * quad R⁻¹ (w x - optimal R ρ p x)
  have nn : 0 ≤ gap := fun x => mul_nonneg (by norm_num)
    (Transport.quad_nonneg _ pos.inv.posSemidef _)
  have ig : Integrable gap (law ρ) :=
    ((integrable_objective pos hi hw).sub (integrable_objective pos hi ok)).congr
      (ae_of_all _ (gap_at pos ρ p w))
  rw [← sub_nonneg, ← sub_eq_zero, objective_gap pos hi hw]
  refine ⟨integral_nonneg nn, ?_⟩
  rw [integral_eq_zero_iff_of_nonneg nn ig]
  simp [EventuallyEq, gap, quad_zero_iff pos.inv, sub_eq_zero]

end Optimization

section Consequences
variable {ρ H : Space d → ℝ} {Z : ℝ}

theorem fisher_integrand (R : Matrix (Fin d) (Fin d) ℝ) (ρ p : Space d → ℝ) (x : Space d) :
    ρ x * quad R (score ρ p x) = fisherDensity R ρ p x := by
  have eq : (score ρ p x).ofLp = scoreVector (logRatio ρ p) x :=
    funext (gradient_coordinate _ x)
  rw [quad, inner_toEuclideanCLM, eq]
  rfl

theorem fisher_integral (R : Matrix (Fin d) (Fin d) ℝ) (p : Space d → ℝ)
    (mρ : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x) :
    (∫ x, quad R (score ρ p x) ∂law ρ) = fisher R ρ p := by
  rw [integral_law mρ hρ]
  exact integral_congr_ae (ae_of_all _ (fisher_integrand R ρ p))

/-- The optimum of the penalized objective is minus half the Fisher
information. The derivative of KL alone has no factor one half. -/
theorem optimal_value (pos : R.PosDef) (p : Space d → ℝ)
    (mρ : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (hi : Integrable (fun x => quad R (score ρ p x)) (law ρ)) :
    Integrable (integrand R ρ p (optimal R ρ p)) (law ρ) ∧
      objective R ρ p (optimal R ρ p) = -(1/2 : ℝ) * fisher R ρ p := by
  have eq (x : Space d) :
      integrand R ρ p (optimal R ρ p) x = -(1/2 : ℝ) * quad R (score ρ p x) := by
    rw [integrand, optimal_cost pos, optimal, inner_neg_right]
    change -quad R (score ρ p x) + _ = _
    ring
  refine ⟨integrable_objective pos hi (optimal_finite pos hi), ?_⟩
  rw [objective, integral_congr_ae (ae_of_all _ eq), integral_const_mul,
    fisher_integral R p mρ hρ]

/-- At the minimizing velocity the KL rate is the negative Fisher
information of chapter 16, for any fixed positive reference density. -/
theorem optimal_dissipation (h : RegularAt q p v t U) (pos : R.PosDef)
    (velocity : v t = optimal R (q t) p) :
    HasDerivAt (fun s => (tension (law (q s)) (law p)).toReal)
      (-fisher R (q t) p) t ∧ 0 ≤ fisher R (q t) p := by
  refine ⟨(variation h).congr_deriv ?_,
    fisher_nonneg pos.posSemidef (fun x => (h.density_pos t (mem_of_mem_nhds h.neighborhood) x).le)⟩
  rw [velocity, fisher, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [optimal, inner_neg_right, mul_neg, ← fisher_integrand]
  rfl

private theorem score_gibbs (dq : Differentiable ℝ ρ) (hq : ∀ x, 0 < ρ x)
    (dh : Differentiable ℝ H) (hz : 0 < Z) (x : Space d) (j : Fin d) :
    ρ x * score ρ (density H Z) x j = partialD j ρ x + ρ x * partialD j H x := by
  let p := density H Z
  have dp : Differentiable ℝ p := (dh.neg.exp).const_mul _
  have hp (y) : 0 < p y := mul_pos (inv_pos.mpr hz) (Real.exp_pos _)
  have ratio : logRatio ρ p = fun y => Real.log (ρ y) - Real.log (p y) :=
    funext fun y => Real.log_div (hq y).ne' (hp y).ne'
  change ρ x * gradient (logRatio ρ p) x j = _
  rw [gradient_coordinate, ratio, partialD, fderiv_fun_sub
    ((dq x).log (hq x).ne') ((dp x).log (hp x).ne'), fderiv.log (dq x) (hq x).ne',
    fderiv.log (dp x) (hp x).ne']
  have der : fderiv ℝ p x (coord j) = -p x * partialD j H x := density_partial dh Z j x
  simp only [sub_apply, smul_apply, smul_eq_mul, der]
  unfold partialD
  field_simp [(hp x).ne', (hq x).ne']
  ring

/-- For a Gibbs reference the minimizing current is exactly the
Fokker–Planck current with zero antisymmetric drift. -/
theorem optimal_flux (R : Matrix (Fin d) (Fin d) ℝ)
    (dq : Differentiable ℝ ρ) (hq : ∀ x, 0 < ρ x)
    (dh : Differentiable ℝ H) (hz : 0 < Z) :
    flux ρ (optimal R ρ (density H Z)) = current 0 R H ρ := by
  funext i x
  simp only [flux, optimal, Transport.op, PiLp.neg_apply, ofLp_toEuclideanCLM, mulVec,
    dotProduct, current, Matrix.zero_apply, zero_sub, mul_neg, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  have eq := score_gibbs dq hq dh hz x j
  linear_combination -R i j * eq

end Consequences
end TST.CurrentVariation
