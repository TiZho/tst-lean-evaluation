module

public import TST.GaussianRegression
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

@[expose] public section
noncomputable section
namespace TST.PrecisionGraph
open MeasureTheory ProbabilityTheory Matrix

abbrev PairSpace := EuclideanSpace ℝ (Fin 2)
abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Corrélation des deux projections sous la loi spécifiée. -/
def correlation (P : Measure PairSpace) : ℝ :=
  covariance (fun y => y 0) (fun y => y 1) P /
    Real.sqrt (variance (fun y => y 0) P * variance (fun y => y 1) P)

/-- 15.7. Indépendance et corrélation sous une loi gaussienne bivariée de précision K. -/
theorem bivariate (K : PairMatrix) (pos : K.PosDef) (m : PairSpace) :
    let P := multivariateGaussian m K⁻¹
    (IndepFun (fun y => y 0) (fun y => y 1) P ↔ K 0 1 = 0) ∧
    correlation P = -K 0 1 / Real.sqrt (K 0 0 * K 1 1) := by
  intro P
  have det := pos.det_pos
  have entries : K⁻¹ 0 1 = -K 0 1 / K.det ∧ K⁻¹ 0 0 = K 1 1 / K.det ∧
      K⁻¹ 1 1 = K 0 0 / K.det := by
    simp [Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv, div_eq_inv_mul]
  have ps := pos.inv.posSemidef
  have cov := covariance_eval_multivariateGaussian (μ := m) ps 0 1
  let evalPair := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
  have joint : HasGaussianLaw (fun y : PairSpace => (y 0, y 1)) P :=
    HasGaussianLaw.map_of_measurable evalPair (IsGaussian.hasGaussianLaw_id (μ := P))
      evalPair.continuous.measurable
  constructor
  · have zero : covariance (fun y => y 0) (fun y => y 1) P = 0 ↔ K 0 1 = 0 := by
      rw [cov, entries.1]
      simp [det.ne']
    exact ⟨fun indep => zero.mp (indep.covariance_eq_zero joint.fst.memLp_two joint.snd.memLp_two),
      fun h => joint.indepFun_of_covariance_eq_zero (zero.mpr h)⟩
  · unfold correlation
    rw [cov, variance_eval_multivariateGaussian ps, variance_eval_multivariateGaussian ps,
      entries.1, entries.2.1, entries.2.2, div_mul_div_comm, mul_comm (K 1 1) (K 0 0),
      Real.sqrt_div (mul_nonneg pos.diag_pos.le pos.diag_pos.le), ← sq, Real.sqrt_sq det.le]
    field_simp [det.ne']

/-- Version conditionnelle de 15.7. Les autres coordonnées forment le premier
bloc et la paire étudiée le second, dans la désintégration de 15.4. -/
theorem conditional_pair {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (B : Matrix I (Fin 2) ℝ) (D : PairMatrix)
    (pos : (fromBlocks A B Bᵀ D).PosDef) (a : EuclideanSpace ℝ I) (b : PairSpace) :
    let K := (fromBlocks A B Bᵀ D)⁻¹.toBlocks₂₂
    let P := fun x => multivariateGaussian (GaussianRegression.regressionMean A B a b x)
      (D - Bᵀ * A⁻¹ * B)
    (∀ x, (IndepFun (fun y => y 0) (fun y => y 1) (P x) ↔ K 0 1 = 0) ∧
      correlation (P x) = -K 0 1 / Real.sqrt (K 0 0 * K 1 1)) ∧
    ((∀ᵐ x ∂multivariateGaussian a A, IndepFun (fun y => y 0) (fun y => y 1) (P x)) ↔
      K 0 1 = 0) := by
  intro K P
  have kp : K.PosDef := pos.inv.submatrix Sum.inr_injective
  have hx x := bivariate K kp (GaussianRegression.regressionMean A B a b x)
  have hk : K⁻¹ = D - Bᵀ * A⁻¹ * B := (GaussianRegression.precision_blocks A B D pos).1
  simp only [hk] at hx
  have point (x) : (IndepFun (fun y => y 0) (fun y => y 1) (P x) ↔ K 0 1 = 0) ∧
      correlation (P x) = -K 0 1 / Real.sqrt (K 0 0 * K 1 1) := hx x
  refine ⟨point, ?_⟩
  simp only [(point _).1, Filter.eventually_const]

end TST.PrecisionGraph
