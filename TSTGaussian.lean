module

public import TST.StatisticalGeometry
public import TST.ObservedPotential
public import MathFin.Probability.Laws.Quantile
public import MathFin.Probability.Gaussian.GaussianMoments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
namespace TST.GaussianModel
open MeasureTheory ProbabilityTheory WithLp Set
open scoped RealInnerProductSpace NNReal MatrixOrder Matrix.Norms.L2Operator
variable {d : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev coordinates (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

def potential (L : Space d ≃L[ℝ] Space d) (μ x : Space d) := ‖L.symm (x-μ)‖^2 / 2
def precision (L : Space d ≃L[ℝ] Space d) :=
  L.symm.toContinuousLinearMap.adjoint.comp L.symm.toContinuousLinearMap
def covariance (L : Space d ≃L[ℝ] Space d) :=
  L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint

theorem inverse_covariance (L : Space d ≃L[ℝ] Space d) :
    (precision L).comp (covariance L) = ContinuousLinearMap.id ℝ _ ∧
    (covariance L).comp (precision L) = ContinuousLinearMap.id ℝ _ := by
  have e : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by ext x; simp
  have f : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by ext x; simp
  have e' := congrArg ContinuousLinearMap.adjoint e
  have f' := congrArg ContinuousLinearMap.adjoint f
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at e' f'
  constructor
  · ext1 x
    simpa [precision,covariance] using DFunLike.congr_fun e' x
  · ext1 x
    simp only [covariance,precision,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    have hx := DFunLike.congr_fun f' (L.symm x)
    change L (L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint (L.symm x))) = x
    rw [show L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint (L.symm x)) = L.symm x from hx]
    simp

theorem geometry (L : Space d ≃L[ℝ] Space d) (μ x : Space d) :
    potential L μ x = ⟪x-μ, precision L (x-μ)⟫ / 2 ∧
    HasGradientAt (potential L μ) (precision L (x-μ)) x ∧
    HasFDerivAt (fun y => precision L (y-μ)) (precision L) x := by
  have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ)
  constructor
  · unfold potential precision
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]; rfl
  constructor
  · have dh := h.norm_sq.const_mul (1/2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert dh using 1
    · ext v; simp [potential]; ring
    · ext1 v
      simp [precision,InnerProductSpace.toDual_apply_apply,ContinuousLinearMap.adjoint_inner_left]
  · simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using (precision L).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ)

/-- 13.11. Au centre, la Hessienne relevée est la forme bilinéaire de la
précision composée avec la différentielle de l'observation. -/
theorem observed_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : Space d ≃L[ℝ] Space d) (μ : Space d) {Y : E → Space d}
    (smooth : ContDiff ℝ 2 Y) {z : E} (center : Y z = μ) (v w : E) :
    fderiv ℝ (fderiv ℝ (potential L μ ∘ Y)) z v w =
      ⟪precision L (fderiv ℝ Y z v), fderiv ℝ Y z w⟫ := by
  have hp : ContDiff ℝ 2 (potential L μ) := by
    change ContDiff ℝ 2 (fun x => ‖L.symm (x - μ)‖^2 / 2)
    have linear : ContDiff ℝ 2 (fun x => L.symm (x - μ)) := by fun_prop
    exact (linear.norm_sq ℝ).div_const 2
  have first : fderiv ℝ (potential L μ) = fun x => innerSL ℝ (precision L (x - μ)) := by
    funext x
    exact (geometry L μ x).2.1.hasFDerivAt.fderiv
  have second := (innerSL ℝ (E := Space d)).hasFDerivAt.comp μ (geometry L μ μ).2.2
  rw [(ObservedPotential.pullback smooth hp z).2, center, first]
  change ((fderiv ℝ ((innerSL ℝ) ∘ (fun x => precision L (x - μ))) μ)
    (fderiv ℝ Y z v)) (fderiv ℝ Y z w) + _ = _
  rw [second.fderiv]
  simp
  rfl

/-- Une direction invisible non nulle annule la forme contre toute autre
direction et interdit une minoration quadratique uniforme strictement positive. -/
theorem observed_degenerate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : Space d ≃L[ℝ] Space d) (μ : Space d) {Y : E → Space d}
    (smooth : ContDiff ℝ 2 Y) {z : E} (center : Y z = μ)
    {v : E} (nonzero : v ≠ 0) (hidden : fderiv ℝ Y z v = 0) :
    let B := fderiv ℝ (fderiv ℝ (potential L μ ∘ Y)) z
    (∀ w, B v w = 0) ∧ ¬ ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖^2 ≤ B u u := by
  intro B
  have null (w : E) : B v w = 0 := by
    simp [B, observed_hessian L μ smooth center, hidden]
  refine ⟨null, ?_⟩
  rintro ⟨c, hc, bound⟩
  have h := bound v
  rw [null] at h
  exact (not_lt_of_ge h) (mul_pos hc (pow_pos (norm_pos_iff.mpr nonzero) 2))

def sample (L : Space d ≃L[ℝ] Space d) (μ : Space d) (z : Fin d → ℝ) :=
  μ + L (toLp 2 z)
def law (L : Space d ≃L[ℝ] Space d) (μ : Space d) := (coordinates d).map (sample L μ)
private theorem meas_sample (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    Measurable (sample L μ) := measurable_const.add
      (L.continuous.measurable.comp (PiLp.volume_preserving_toLp (Fin d)).measurable)
private theorem meas_H (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    Measurable (potential L μ) := by unfold potential; fun_prop

theorem whiten_sample (L : Space d ≃L[ℝ] Space d) (μ : Space d) (z : Fin d → ℝ) :
    2 * potential L μ (sample L μ z) = ∑ i, z i ^ 2 := by
  simp [potential,sample,EuclideanSpace.real_norm_sq_eq]; ring

/-- Densité dans les coordonnées normales indépendantes. -/
def productPDF (z : Fin d → ℝ) := ∏ i, gaussianPDFReal 0 1 (z i)
private theorem prod_density (d : ℕ) :
    coordinates d = volume.withDensity (fun z => ENNReal.ofReal (productPDF z)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal]
  · change ENNReal.ofReal (∫ z, productPDF z ∂(Measure.pi (fun _ : Fin d => volume)).restrict _) = _
    rw [Measure.restrict_pi_pi]
    unfold productPDF
    rw [integral_fintype_prod_eq_prod]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:ℝ≥0) ≠ 0) (s i)).symm
  · exact (Integrable.fintype_prod (f := fun _ : Fin d => gaussianPDFReal 0 1)
      (fun _ => integrable_gaussianPDFReal _ _)).integrableOn
  · exact Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _

def shape (L : Space d ≃L[ℝ] Space d) (μ x : Space d) :=
  productPDF (ofLp (L.symm (x-μ)))

private theorem scales_volume (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    volume.map (sample L μ) =
      ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume := by
  have e := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Space d))
    L.toLinearEquiv.isUnit_det'.ne_zero
  have h := (PiLp.volume_preserving_toLp (Fin d)).map_eq
  change Measure.map ((fun x => μ+x) ∘ L ∘ toLp 2) volume = _
  rw [← Measure.map_map (measurable_const_add μ) ((L.continuous.measurable).comp
    (PiLp.volume_preserving_toLp (Fin d)).measurable), ← Measure.map_map L.continuous.measurable
      (PiLp.volume_preserving_toLp (Fin d)).measurable,h]
  change ((volume.map L.toLinearEquiv.toLinearMap).map (fun x => μ+x)) = _
  rw [e,Measure.map_smul, (measurePreserving_add_left volume μ).map_eq]; fun_prop

theorem density (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    law L μ = volume.withDensity (fun x => ENNReal.ofReal
      (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| * shape L μ x)) := by
  let c := |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|
  have hg : Measurable (fun x => ENNReal.ofReal (shape L μ x)) := by
    unfold shape productPDF
    fun_prop (disch := exact measurable_gaussianPDFReal _ _)
  have changeRef : law L μ = (volume.map (sample L μ)).withDensity
      (fun x => ENNReal.ofReal (shape L μ x)) := by
    ext s hs
    rw [withDensity_apply _ hs,setLIntegral_map hs hg (meas_sample L μ),law,
      Measure.map_apply (meas_sample L μ) hs,prod_density,withDensity_apply _ ((meas_sample L μ) hs)]
    simp [shape,sample]
  rw [changeRef,scales_volume,withDensity_smul_measure,← withDensity_smul _ hg]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

theorem anchored (L : Space d ≃L[ℝ] Space d) (μ x : Space d) :
    -Real.log (shape L μ x / shape L μ μ) = potential L μ x := by
  have form (y : Space d) : shape L μ y =
      (1 / Real.sqrt (2*Real.pi))^d * Real.exp (-potential L μ y) := by
    simp [shape,productPDF,gaussianPDFReal,Finset.prod_mul_distrib,potential,
      ← Real.exp_sum,EuclideanSpace.real_norm_sq_eq,Finset.sum_div]
    left
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib,Finset.sum_div]
    simp [neg_div]
  rw [form,form]
  have nz : (1 / Real.sqrt (2*Real.pi))^d ≠ 0 := by positivity
  rw [show potential L μ μ = 0 by simp [potential], neg_zero,Real.exp_zero,mul_one,
    mul_div_cancel_left₀ _ nz, Real.log_exp,neg_neg]

/-- Loi du χ² par sa définition comme somme des carrés de d normales indépendantes. -/
def chiSquare (d : ℕ) := (coordinates d).map (fun z => ∑ i, z i ^ 2)
instance (d : ℕ) : IsProbabilityMeasure (chiSquare d) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun z : Fin d → ℝ => ∑ i, z i^2)).aemeasurable).mpr inferInstance

theorem twice_law (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    (law L μ).map (fun x => 2 * potential L μ x) = chiSquare d := by
  rw [law,Measure.map_map (show Measurable (fun x => 2 * potential L μ x) from measurable_const.mul (meas_H L μ)) (meas_sample L μ)]
  exact Measure.map_congr (Filter.Eventually.of_forall (whiten_sample L μ))

theorem mean_energy (L : Space d ≃L[ℝ] Space d) (μ : Space d) :
    (∫ x, potential L μ x ∂law L μ) = d / 2 := by
  rw [law,integral_map (meas_sample L μ).aemeasurable (meas_H L μ).aestronglyMeasurable]
  have e (z : Fin d → ℝ) : potential L μ (sample L μ z) = (∑ i, z i^2) / 2 := by
    linarith [whiten_sample L μ z]
  simp_rw [e]
  rw [integral_div]
  have mp i := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have int : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs,sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (p := 2) (by norm_num)
  have hi (i : Fin d) : Integrable (fun z => z i ^ 2) (coordinates d) :=
    ((mp i).integrable_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) _)).mpr int
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have m (i : Fin d) : (∫ z, z i ^ 2 ∂coordinates d) = 1 := by
    have eq := integral_map (mp i).measurable.aemeasurable
      (μ := coordinates d) (f := fun x : ℝ => x^2) (by fun_prop)
    rw [(mp i).map_eq,MathFin.integral_sq_gaussianReal] at eq
    exact eq.symm
  simp [m]

private theorem atomless (d : ℕ) [NeZero d] : NullSingletonClass (chiSquare d) := by
  let L := ContinuousLinearEquiv.refl ℝ (Space d)
  constructor
  intro t
  rw [← twice_law L 0,Measure.map_apply (show Measurable (fun x => 2 * potential L 0 x) from measurable_const.mul (meas_H L 0)) (measurableSet_singleton _)]
  rw [density]
  apply withDensity_absolutelyContinuous
  apply measure_mono_null (t := Metric.sphere (0 : Space d) (Real.sqrt t))
    _ (Measure.addHaar_sphere volume _ _)
  intro x hx
  have eq : ‖x‖^2 = t := by
    have he : 2 * (‖x‖^2 / 2) = t := by simpa [potential,L] using hx
    linarith
  simp [← eq]

theorem coverage [NeZero d] (L : Space d ≃L[ℝ] Space d) (μ : Space d) (ε : ℝ)
    (lo : 0 < ε) (hi : ε < 1) :
    let q := MathFin.quantile (chiSquare d) (1-ε)
    (law L μ).real {x | 2 * potential L μ x ≤ q} = 1-ε := by
  intro q
  let _ := atomless d
  have eq := MathFin.cdf_quantile (μ := chiSquare d) MathFin.continuous_cdf
    (show 1-ε ∈ Ioo 0 1 by constructor <;> linarith)
  change cdf (chiSquare d) q = 1-ε at eq
  rw [cdf_eq_real,← twice_law L μ,measureReal_def,
    Measure.map_apply (show Measurable (fun x => 2 * potential L μ x) from measurable_const.mul (meas_H L μ)) measurableSet_Iic] at eq
  exact eq

/-- Tout paramètre de covariance défini positif fournit le facteur inversible utilisé ci-dessus. -/
theorem gaussian_factor (μ : Space d) (S : Matrix (Fin d) (Fin d) ℝ) (pos : S.PosDef) :
    ∃ L : Space d ≃L[ℝ] Space d, law L μ = multivariateGaussian μ S ∧
      covariance L = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have unit : IsUnit R := ((CFC.isUnit_sqrt_iff S pos.posSemidef.nonneg).mpr pos.isUnit).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toAlgHom.toRingHom.toMonoidHom
  let L := ContinuousLinearEquiv.ofUnit unit.unit
  have he : L.toContinuousLinearMap = R := unit.unit_spec
  refine ⟨L,?_,?_⟩
  · rw [multivariateGaussian,← map_pi_eq_stdGaussian,Measure.map_map]
    · unfold law sample
      congr 1
    · fun_prop
    · exact (PiLp.volume_preserving_toLp (Fin d)).measurable
  · have hs : IsSelfAdjoint R := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
    rw [covariance,he,hs.adjoint_eq,← ContinuousLinearMap.mul_def]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) * Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) = _
    rw [← map_mul,CFC.sqrt_mul_sqrt_self _ pos.posSemidef.nonneg]

/-- Le facteur jacobien commun s'annule dans le rapport des densités physiques. -/
theorem density_ratio (L : Space d ≃L[ℝ] Space d) (μ x : Space d) :
    let c := |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|;
    -Real.log ((c * shape L μ x) / (c * shape L μ μ)) = potential L μ x := by
  intro c
  have hc : c ≠ 0 := abs_ne_zero.mpr (inv_ne_zero L.toLinearEquiv.isUnit_det'.ne_zero)
  rw [mul_div_mul_left _ _ hc,anchored]

theorem white_gradient (z : Space d) :
    HasGradientAt (fun v : Space d => ‖v‖^2 / 2) z z := by
  have e : potential (ContinuousLinearEquiv.refl ℝ (Space d)) 0 = (fun v => ‖v‖^2 / 2) := by
    funext v; simp [potential]
  simpa [e,precision,ContinuousLinearMap.adjoint_id] using (geometry (ContinuousLinearEquiv.refl ℝ (Space d)) 0 z).2.1

end TST.GaussianModel

@[expose] public section
namespace TST.StatisticalNormalization
open MeasureTheory ProbabilityTheory Set

/-- 12.8. L'inverse généralisé est évalué dans l'intervalle ouvert presque sûrement. -/
theorem quantile_coordinates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (law : HasLaw X μ P) (continuous : Continuous (cdf μ)) :
    let U := fun ω => cdf μ (X ω)
    HasLaw U (volume.restrict (Ioo 0 1)) P ∧
    (∀ᵐ ω ∂P, U ω ∈ Ioo 0 1) ∧
    HasLaw (fun ω => MathFin.quantile (gaussianReal 0 1) (U ω)) (gaussianReal 0 1) P := by
  intro U
  have uniform := MathFin.hasLaw_cdf law continuous
  exact ⟨uniform, (uniform.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioo)).mpr
    (ae_restrict_mem measurableSet_Ioo), (MathFin.hasLaw_quantile _).comp uniform⟩

end TST.StatisticalNormalization
