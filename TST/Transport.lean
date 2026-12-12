module

public import TST.Wasserstein
public import TST.GaussianFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
namespace TST.Transport
open GaussianModel GaussianFlow Langevin MeasureTheory Set Matrix
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator
variable {d : ℕ}

variable (G : Matrix (Fin d) (Fin d) ℝ) (μ ν : Measure (Space d))

abbrev op : Space d →L[ℝ] Space d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) G

/-- The squared weighted distance is the infimum of the quadratic
cost over all joint laws with the prescribed marginals. -/
def squared : ℝ≥0∞ :=
  ⨅ γ : Coupling μ ν, ∫⁻ p, ENNReal.ofReal (quad G (p.1 - p.2)) ∂γ.law

def distance := squared G μ ν ^ (1 / 2 : ℝ)

theorem quad_nonneg (hg : G.PosSemidef) (v : Space d) : 0 ≤ quad G v := by
  simpa [quad, inner_toEuclideanCLM] using hg.dotProduct_mulVec_nonneg v.ofLp

theorem quad_continuous : Continuous (quad G) :=
  continuous_id.inner (op G).continuous

private theorem cost_measurable :
    Measurable (fun p : Space d × Space d => ENNReal.ofReal (quad G (p.1 - p.2))) :=
  ((quad_continuous G).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

/-- At the identity we recover exactly the squared distance of S16. -/
theorem identity_metric : squared (1 : Matrix (Fin d) (Fin d) ℝ) μ ν = wasserstein₂ μ ν ^ (2 : ℝ) := by
  rw [wasserstein₂, ENNReal.iInf_rpow_of_pos (by norm_num)]
  refine iInf_congr fun γ => ?_
  have h : Measurable (fun p : Space d × Space d => p.1 - p.2) := measurable_fst.sub measurable_snd
  have eq := eLpNorm_nnreal_pow_eq_lintegral (μ := γ.law) (p := 2)
    (by norm_num) h.aestronglyMeasurable
  simpa [quad, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using eq.symm

theorem distance_identity : distance (1 : Matrix (Fin d) (Fin d) ℝ) μ ν = wasserstein₂ μ ν := by
  rw [distance, identity_metric, one_div, ENNReal.rpow_rpow_inv (by norm_num)]

/-- Independent endpoints give a finite cost for any two laws with
finite second moments. No optimal coupling is assumed. -/
theorem squared_lt_top [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hg : G.PosSemidef) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    squared G μ ν < ⊤ := by
  let γ : Coupling μ ν :=
    ⟨μ.prod ν, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq⟩
  let D (p : Space d × Space d) := p.1 - p.2
  have hD : MemLp D 2 γ.law :=
    (hμ.comp_measurePreserving (measurePreserving_fst (ν := ν))).sub
      (hν.comp_measurePreserving (measurePreserving_snd (μ := μ)))
  have hi : Integrable (fun p => quad G (D p)) γ.law := by
    refine (hD.norm.integrable_mul (hD.continuousLinearMap_comp (op G)).norm).mono
      ((quad_continuous G).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => (norm_inner_le_norm (𝕜 := ℝ) (D p) (op G (D p))).trans
      (le_abs_self _)
  unfold squared
  refine (iInf_le _ γ).trans_lt ?_
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p =>
    quad_nonneg G hg (D p))).mp hi.hasFiniteIntegral

section Paths
variable {T : ℝ} (X : ℝ → Space d)

def energy (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 T, ENNReal.ofReal (quad G (deriv X t))

/-- The linear term in the expansion of the quadratic cost at u. -/
private def slopeAt (u : Space d) : Space d →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (op G) + innerSL ℝ (op G u)

private theorem slope_self (u : Space d) : slopeAt G u u = 2 * quad G u := by
  change ⟪u, op G u⟫ + ⟪op G u, u⟫ = _
  rw [real_inner_comm u (op G u), two_mul]
  rfl

private theorem slope_bound (hg : G.PosSemidef) (u v : Space d) (t : ℝ) :
    t * slopeAt G u v ≤ t ^ 2 * quad G v + quad G u := by
  have h := quad_nonneg G hg (t • v - u)
  simp only [quad, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at h
  change t * (⟪u, op G v⟫ + ⟪op G u, v⟫) ≤ _
  rw [real_inner_comm v (op G u)]
  unfold quad op
  linarith

/-- Integrate the supporting linear inequality. Only the scalar
projection needs the fundamental theorem of calculus. -/
private theorem displacement_real (hg : G.PosSemidef) (ht : 0 < T)
    (ac : AbsolutelyContinuousOnInterval X 0 T)
    (hi : IntegrableOn (fun t => quad G (deriv X t)) (Ioc 0 T)) :
    quad G (X T - X 0) ≤ T * ∫ t in Ioc 0 T, quad G (deriv X t) := by
  let u := X T - X 0
  let f := slopeAt G u
  have hf := f.lipschitzWith.comp_absolutelyContinuousOnInterval ac
  have diff : ∀ᵐ t ∂volume.restrict (Ioc 0 T), DifferentiableAt ℝ X t := by
    filter_upwards [ae_restrict_of_ae ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      ae_restrict_mem measurableSet_Ioc] with t hd hm
    exact hd (by rw [uIcc_of_le ht.le]; exact Ioc_subset_Icc_self hm)
  have bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      T * deriv (f ∘ X) t ≤ T ^ 2 * quad G (deriv X t) + quad G u := by
    filter_upwards [diff] with t hd
    rw [(f.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
    exact slope_bound G hg u _ T
  have h := integral_mono_ae (hf.intervalIntegrable_deriv.1.const_mul T)
    ((hi.const_mul (T ^ 2)).add (integrable_const (quad G u))) bound
  have ftc := hf.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.le, Function.comp_apply, Function.comp_apply,
    ← map_sub, show f (X T - X 0) = 2 * quad G u from slope_self G u] at ftc
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, ftc, integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le ht.le,
    sub_zero, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ht
  change T * quad G u ≤ _
  linarith

theorem displacement (hg : G.PosSemidef) (ht : 0 ≤ T)
    (ac : AbsolutelyContinuousOnInterval X 0 T) :
    ENNReal.ofReal (quad G (X 0 - X T)) ≤ ENNReal.ofReal T * energy G X T := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [quad]
  by_cases fin : energy G X T = ⊤
  · rw [fin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne']
    exact le_top
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun t => quad G (deriv X t) :=
    ae_of_all _ fun _ => quad_nonneg G hg _
  have hi : IntegrableOn (fun t => quad G (deriv X t)) (Ioc 0 T) :=
    ⟨((quad_continuous G).measurable.comp (measurable_deriv X)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (lt_top_iff_ne_top.mpr fin)⟩
  have rev : quad G (X 0 - X T) = quad G (X T - X 0) := by
    rw [← neg_sub (X T) (X 0)]
    simp only [quad, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [rev, energy, ← ofReal_integral_eq_lintegral_ofReal hi nn,
    ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal (displacement_real G X hg ht ac hi)

end Paths

/-- The joint law of any two random vectors is an admissible coupling. -/
theorem squared_le_joint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → Space d} (mx : Measurable X) (my : Measurable Y) :
    squared G (P.map X) (P.map Y) ≤ ∫⁻ ω, ENNReal.ofReal (quad G (X ω - Y ω)) ∂P := by
  let pair (ω : Ω) := (X ω, Y ω)
  have mp : Measurable pair := mx.prodMk my
  let γ : Coupling (P.map X) (P.map Y) :=
    ⟨P.map pair, by rw [Measure.map_map measurable_fst mp]; rfl,
      by rw [Measure.map_map measurable_snd mp]; rfl⟩
  unfold squared
  refine (iInf_le _ γ).trans_eq ?_
  exact lintegral_map (cost_measurable G) mp

/-- Coupling each point to itself gives the zero cost needed for the
stationary competitor in the variational transport step. -/
theorem squared_self : squared G μ μ = 0 := by
  have h := squared_le_joint G μ (measurable_id (α := Space d)) measurable_id
  simpa [quad] using h

/-- Proposition 22.1. The extended integral allows infinite expected
energy as well. A finite energy gives a finite upper bound. -/
theorem particle_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → Space d) {T : ℝ} (ht : 0 ≤ T) (hg : G.PosSemidef)
    (m0 : Measurable (X 0)) (mT : Measurable (X T))
    (ac : ∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval (fun t => X t ω) 0 T) :
    squared G (P.map (X 0)) (P.map (X T)) ≤
      ENNReal.ofReal T * ∫⁻ ω, energy G (fun t => X t ω) T ∂P := by
  refine (squared_le_joint G P m0 mT).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae (ac.mono fun ω h => displacement G (fun t => X t ω) hg ht h)

/-- Point masses have only one possible displacement. -/
theorem squared_dirac (x y : Space d) :
    squared G (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal (quad G (x - y)) := by
  let γ₀ : Coupling (Measure.dirac x) (Measure.dirac y) :=
    ⟨Measure.dirac (x, y), Measure.map_dirac' measurable_fst _,
      Measure.map_dirac' measurable_snd _⟩
  have : Nonempty (Coupling (Measure.dirac x) (Measure.dirac y)) := ⟨γ₀⟩
  unfold squared
  refine (iInf_congr (g := fun _ => ENNReal.ofReal (quad G (x - y))) fun γ => ?_).trans
    iInf_const
  have hp : IsProbabilityMeasure γ.law := by
    apply (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).mp
    rw [γ.fst]
    infer_instance
  have hx : ∀ᵐ z ∂γ.law.map Prod.fst, z = x := by rw [γ.fst, ae_dirac_eq]; simp
  have hy : ∀ᵐ z ∂γ.law.map Prod.snd, z = y := by rw [γ.snd, ae_dirac_eq]; simp
  calc
    _ = ∫⁻ _p, ENNReal.ofReal (quad G (x - y)) ∂γ.law := by
      apply lintegral_congr_ae
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx,
        ae_of_ae_map measurable_snd.aemeasurable hy] with p h₁ h₂
      rw [h₁, h₂]
    _ = _ := by simp

theorem wasserstein_dirac (x y : Space d) :
    wasserstein₂ (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal ‖x - y‖ := by
  rw [← distance_identity, distance, squared_dirac]
  have eq : quad (1 : Matrix (Fin d) (Fin d) ℝ) (x - y) = ‖x - y‖ ^ 2 := by simp [quad]
  rw [eq, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv (by norm_num)]

section Coordinates
variable (B : (Matrix (Fin d) (Fin d) ℝ)ˣ)

/-- The inverse transpose and the inverse act on the two slots of G. -/
def transformed : Matrix (Fin d) (Fin d) ℝ :=
  B.invᵀ * G * B.inv

theorem transformed_posDef (hg : G.PosDef) : (transformed G B).PosDef := by
  have hu : IsUnit B.inv := ⟨B⁻¹, rfl⟩
  simpa only [transformed, conjTranspose_eq_transpose_of_trivial] using
    hg.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)

private theorem undo (x : Space d) : op B.inv (op B.val x) = x := by
  change (op B.inv * op B.val) x = x
  unfold op
  rw [← map_mul, B.inv_val, map_one]
  rfl

theorem quad_transformed (v : Space d) :
    quad (transformed G B) v = quad G (op B.inv v) := by
  have adj : op B.invᵀ = (op B.inv).adjoint := by
    simpa only [op, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      ContinuousLinearMap.star_eq_adjoint] using
      map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) B.inv
  unfold op at adj
  simp only [transformed, quad, op, map_mul, mul_apply_eq_comp, adj,
    ContinuousLinearMap.adjoint_inner_right]

/-- Every coupling provides a coupling of the image laws by applying
the same map to both coordinates. -/
private theorem squared_map_le (H : Matrix (Fin d) (Fin d) ℝ)
    (F : Space d →L[ℝ] Space d) (eq : ∀ v, quad H (F v) = quad G v) :
    squared H (μ.map F) (ν.map F) ≤ squared G μ ν := by
  refine le_iInf fun γ => ?_
  have mf := F.continuous.measurable
  have h := squared_le_joint H γ.law (mf.comp measurable_fst) (mf.comp measurable_snd)
  rw [← Measure.map_map mf measurable_fst, ← Measure.map_map mf measurable_snd,
    γ.fst, γ.snd] at h
  simpa only [Function.comp_apply, ← map_sub, eq] using h

/-- Proposition 22.2, squared form. The reverse inequality uses the
inverse map, without assuming existence of an optimal plan. -/
theorem squared_coordinates :
    squared (transformed G B) (μ.map (op B.val)) (ν.map (op B.val)) = squared G μ ν := by
  apply le_antisymm
  · exact squared_map_le G μ ν (transformed G B) (op B.val) fun v => by rw [quad_transformed, undo]
  · have h := squared_map_le (transformed G B) (μ.map (op B.val)) (ν.map (op B.val))
      G (op B.inv) (fun v => (quad_transformed G B v).symm)
    have inv : (op B.inv) ∘ (op B.val) = id := funext (undo B)
    rwa [Measure.map_map (op B.inv).continuous.measurable (op B.val).continuous.measurable,
      Measure.map_map (op B.inv).continuous.measurable (op B.val).continuous.measurable,
      inv, Measure.map_id, Measure.map_id] at h

theorem distance_coordinates :
    distance (transformed G B) (μ.map (op B.val)) (ν.map (op B.val)) = distance G μ ν := by
  rw [distance, squared_coordinates, distance]

end Coordinates
end TST.Transport
