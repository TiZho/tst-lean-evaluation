module

public import TST.ContractionError
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section
namespace TST.RatioLimit
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open ProbabilityTheory
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- 8.2. Les moyennes A et R sont indexées à partir de N = n+1.
La preuve par ouverts ignore les dénominateurs nuls hors de la zone régulière. -/
theorem delta (A R : ℕ → Ω → ℝ) (u v : ℝ) (hv : 0 < v) (Z : Ξ → ℝ × ℝ)
    (ha : ∀ n, Measurable (A n)) (hr : ∀ n, Measurable (R n))
    (clt : TendstoInDistribution (fun n ω =>
      (Real.sqrt (n+1 : ℕ) * (A n ω-u), Real.sqrt (n+1 : ℕ) * (R n ω-v)))
      atTop Z (fun _ => μ) ν) :
    TendstoInDistribution (fun n ω => Real.sqrt (n+1 : ℕ) * (A n ω/R n ω-u/v))
      atTop (fun ω => ((Z ω).1-u/v*(Z ω).2)/v) (fun _ => μ) ν := by
  let c := fun n : ℕ => Real.sqrt (n+1 : ℕ)
  have cp (n) : 0 < c n := by unfold c; positivity
  have lim : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have prob : TendstoInMeasure μ (fun n _ => (c n)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => lim)
  let X := fun n ω => (c n*(A n ω-u),c n*(R n ω-v))
  let Y := fun n ω => c n*(A n ω/R n ω-u/v)
  let W := fun ω => ((Z ω).1-u/v*(Z ω).2)/v
  have joint := TendstoInDistribution.prodMk_of_tendstoInMeasure_const X _ Z clt prob
    (fun _ => aemeasurable_const)
  have ym (n) : AEMeasurable (Y n) μ := by unfold Y; fun_prop
  have zm := clt.aemeasurable_limit
  have wm : AEMeasurable W ν := by unfold W; fun_prop
  change TendstoInDistribution Y atTop W (fun _ => μ) ν
  refine ⟨ym,wm,?_⟩
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G ho
  let den := fun z : (ℝ × ℝ) × ℝ => v + z.2*z.1.2
  let f := fun z : (ℝ × ℝ) × ℝ => (z.1.1-u/v*z.1.2)/den z
  let S := {z | den z ≠ 0 ∧ f z ∈ G}
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨nz,mem⟩
    have cd : Continuous den := by unfold den; fun_prop
    have cf : ContinuousAt f z := by unfold f; fun_prop
    exact (cd.continuousAt.eventually_ne nz).and (cf.eventually (ho.mem_nhds mem))
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto joint.tendsto op
  change (ν.map W) G ≤ liminf (fun n => (μ.map (Y n)) G) atTop
  refine le_trans ?_ (h.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)))
  · change (ν.map W) G ≤ (ν.map (fun ω => (Z ω, (0 : ℝ)))) S
    rw [Measure.map_apply_of_aemeasurable wm ho.measurableSet,
      Measure.map_apply_of_aemeasurable joint.aemeasurable_limit op.measurableSet]
    apply measure_mono
    intro ω hω
    simpa [S,den,f,W,hv.ne'] using hω
  · change (μ.map (fun ω => (X n ω,(c n)⁻¹))) S ≤ (μ.map (Y n)) G
    rw [Measure.map_apply_of_aemeasurable (joint.forall_aemeasurable n) op.measurableSet,
      Measure.map_apply_of_aemeasurable (ym n) ho.measurableSet]
    apply measure_mono
    rintro ω ⟨nz,mem⟩
    have eq : den (X n ω,(c n)⁻¹) = R n ω := by
      dsimp [den,X]; field_simp [(cp n).ne']; ring
    rw [eq] at nz
    change Y n ω ∈ G
    rw [show Y n ω = f (X n ω,(c n)⁻¹) by
      unfold f; rw [eq]; dsimp [X,Y]; field_simp; ring]
    exact mem

theorem gaussian (X Y : Ξ → ℝ) (a v : ℝ)
    (law : HasGaussianLaw (fun ω => (X ω,Y ω)) ν)
    (cx : ∫ ω, X ω ∂ν = 0) (cy : ∫ ω, Y ω ∂ν = 0) :
    let W := fun ω => (X ω-a*Y ω)/v
    HasGaussianLaw W ν ∧ (∫ ω, W ω ∂ν) = 0 ∧
      variance W ν = (variance X ν + a^2*variance Y ν - 2*a*covariance X Y ν)/v^2 := by
  intro W
  let L := v⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have eq : W = v⁻¹ • (X - a • Y) := by ext; simp [W,div_eq_mul_inv,mul_comm]
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact law.map_fun L
  · unfold W
    rw [integral_div,integral_sub law.fst.integrable (law.snd.integrable.const_mul a),
      integral_const_mul,cx,cy]
    simp
  · rw [eq,variance_smul,variance_sub law.fst.memLp_two (law.snd.memLp_two.const_smul a),
      covariance_smul_right,variance_smul]
    ring

end TST.RatioLimit
