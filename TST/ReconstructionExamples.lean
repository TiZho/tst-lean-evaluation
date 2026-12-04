module

public import TST.SampledRotation
public import TST.StatisticalGeometry

@[expose] public section
noncomputable section
namespace TST.ReconstructionExamples
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Topology

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "M₁" => Matrix (Fin 1) (Fin 1) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

def score (μ σ x : ℝ) := (x - μ)^2 / (2 * σ^2)

/-- 14.1. La variance commune normalise la covariance au retard d'une seconde. -/
theorem one_second (k : ℝ) (rate : k = 1/10 ∨ k = 2) :
    let μ : E₁ := WithLp.toLp 2 (fun _ => 10)
    let C := (4 : ℝ) • (1 : M₁)
    let A := (-k) • (1 : M₁)
    let B := (GaussianFlow.dual A 1).adjoint
    let P := multivariateGaussian μ C
    let Q := multivariateGaussian (μ - B μ) (GaussianFlow.innovation C A 1)
    (∀ t ≥ 0, GaussianFlow.evolve μ C A t P = P) ∧
    covariance (fun p : E₁ × E₁ => (B p.1 + p.2) 0) (fun p => p.1 0) (P.prod Q) / 4 =
      Real.exp (-k) := by
  intro μ C A B P Q
  have hk : 0 < k := by rcases rate with rfl | rfl <;> norm_num
  refine ⟨InverseObservation.scalar_stationary μ (by norm_num : (0:ℝ) < 4) hk, ?_⟩
  rw [(InverseObservation.scalar_lag μ (by norm_num : (0:ℝ) < 4) hk
    (by norm_num : (0:ℝ) ≤ 1)).2]
  simp

theorem relaxation_values (x : ℝ) :
    score 10 2 x = (x-10)^2/8 ∧ (2 : ℝ)⁻¹^2 = 1/4 ∧
    (1/10 : ℝ)⁻¹ = 10 ∧ (2 : ℝ)⁻¹ = 1/2 ∧ Real.exp (-2) < Real.exp (-(1/10)) := by
  norm_num [score, Real.exp_lt_exp]

/-- Loi de transition scalaire de moyenne 10+a(x₀−10) et de variance 4(1−a²). -/
theorem expected_score (x₀ a : ℝ) (ha : a^2 ≤ 1) :
    let m := 10 + a*(x₀-10)
    let v := (4*(1-a^2)).toNNReal
    ∫ x, score 10 2 x ∂gaussianReal m v = 1/2 + (score 10 2 x₀ - 1/2)*a^2 := by
  intro m v
  let P := gaussianReal m v
  have lp : MemLp (fun x : ℝ => x - 10) 2 P := (memLp_id_gaussianReal 2).sub (memLp_const 10)
  have moments := variance_eq_sub lp
  have var : variance (fun x : ℝ => x - 10) P = v :=
    (variance_sub_const (μ := P) (X := id) measurable_id.aestronglyMeasurable 10).trans
      variance_id_gaussianReal
  rw [var] at moments
  change (v : ℝ) = (∫ x, (x-10)^2 ∂P) - (∫ x, x-10 ∂P)^2 at moments
  have int : Integrable (fun x : ℝ => x) P := (memLp_id_gaussianReal 2).integrable one_le_two
  have avg : (∫ x, x-10 ∂P) = m-10 := by
    rw [integral_sub int (integrable_const (10:ℝ)), integral_const]
    simp [P, integral_id_gaussianReal]
  have variance_value : (v : ℝ) = 4*(1-a^2) := Real.coe_toNNReal _ (by linarith)
  rw [avg, variance_value] at moments
  simp only [score, integral_div]
  change (∫ x, (x-10)^2 ∂P) / (2 * 2^2) = _
  dsimp only [m] at moments
  linear_combination -moments / 8

/-- La relaxation scalaire fournit le coefficient a et le bilan de puissance moyen. -/
theorem mean_balance (x₀ : ℝ) {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    let a := Real.exp (-k*t)
    let H := fun s : ℝ => 1/2 + (score 10 2 x₀ - 1/2)*Real.exp (-2*k*s)
    (∫ x, score 10 2 x ∂gaussianReal (10 + a*(x₀-10)) (4*(1-a^2)).toNNReal) = H t ∧
      HasDerivAt H (k - 2*k*H t) t ∧ Tendsto H atTop (𝓝 (1/2)) := by
  intro a H
  have decay : a^2 = Real.exp (-2*k*t) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have ha : a^2 ≤ 1 := by rw [decay, Real.exp_le_one_iff]; nlinarith
  refine ⟨(expected_score x₀ a ha).trans (by rw [decay]), ?_, ?_⟩
  · have der := (((hasDerivAt_id t).const_mul (-2*k)).exp.const_mul
      (score 10 2 x₀ - 1/2)).const_add (1/2)
    convert der using 1 <;> dsimp [H]; ring
  · have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < 2*k by linarith))
    simpa [H, Function.comp_def, neg_mul, one_div] using
      (h.const_mul (score 10 2 x₀ - 1/2)).const_add (1/2 : ℝ)

theorem mean_trends {k : ℝ} (hk : 0 < k) :
    StrictMono (fun t : ℝ => 1/2 + (score 10 2 10 - 1/2)*Real.exp (-2*k*t)) ∧
    StrictAnti (fun t : ℝ => 1/2 + (score 10 2 16 - 1/2)*Real.exp (-2*k*t)) := by
  have decreasing {s t : ℝ} (h : s < t) : Real.exp (-2*k*t) < Real.exp (-2*k*s) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by linarith))
  have center : score 10 2 10 = 0 := by norm_num [score]
  have far : score 10 2 16 = 9/2 := by norm_num [score]
  rw [center, far]
  constructor <;> intro s t h <;> linarith [decreasing h]

def cov : M₂ := !![1, 19/20; 19/20, 1]

theorem cov_positive : cov.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cov, conjTranspose_apply]
  · intro x hx
    have nonzero : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext fun i => by fin_cases i <;> simp [h])
    simp [cov, mulVec, dotProduct, Fin.sum_univ_two]
    rcases nonzero with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1),
      sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem cov_inverse : cov⁻¹ = !![400/39, -380/39; -380/39, 400/39] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cov, Matrix.mul_apply, Fin.sum_univ_two]

theorem conditional_split (x y : ℝ) :
    StatisticalGeometry.energy cov⁻¹ ![x,y] =
      score 0 1 y + (x - 19/20*y)^2 / (2*(1-(19/20)^2)) := by
  rw [cov_inverse]
  simp [StatisticalGeometry.energy, mulVec, dotProduct, Fin.sum_univ_two, score]
  ring

/-- 14.2. Les modes (1,±1) conservent leurs valeurs propres après normalisation. -/
theorem correlated_modes :
    cov *ᵥ ![1,1] = (39/20 : ℝ) • ![1,1] ∧
    cov *ᵥ ![1,-1] = (1/20 : ℝ) • ![1,-1] ∧
    StatisticalGeometry.energy cov⁻¹ ![2,2] = 80/39 ∧
    StatisticalGeometry.energy cov⁻¹ ![2,-2] = 80 ∧
    ∀ sign : ℝ, sign^2 = 1 → score 0 1 2 + score 0 1 (sign*2) = 4 := by
  rw [cov_inverse]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [cov, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [cov, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [StatisticalGeometry.energy, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [StatisticalGeometry.energy, mulVec, dotProduct, Fin.sum_univ_two]
  · intro sign hs; norm_num [score, mul_pow, hs]

/-- 14.3. Les deux contrats distinguent rareté et admissibilité. -/
theorem nominal_guards :
    (63.5 : ℝ) ∈ Icc (60-2*2) (60+2*2) ∧ 63 < (63.5 : ℝ) ∧
    (65 : ℝ) ∉ Icc (60-2*2) (60+2*2) ∧ (65 : ℝ) ≤ 70 ∧
    ∀ x : ℝ, score 60 2 x ≤ 9/8 ↔ x ∈ Icc 57 63 := by
  norm_num [Set.mem_Icc, score]
  intro x
  constructor
  · intro h
    have bound : |x - 60| ≤ 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
      rw [sq_abs]; linarith)
    obtain ⟨hl, hu⟩ := abs_le.mp bound
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl,hu⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Cent tirages indépendants. Le complément du rectangle compte au moins une alerte. -/
theorem monitoring :
    let P := gaussianReal 0 1
    let window := Icc (-2 : ℝ) 2
    (Measure.pi (fun _ : Fin 100 => P)).real (univ.pi (fun _ => window))ᶜ =
      1 - (P.real window)^100 := by
  intro P window
  rw [probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  rw [measureReal_def, Measure.pi_pi]
  simp [measureReal_def, window]

theorem reference_change :
    score 60 2 64 = 2 ∧ score 60 4 64 = 1/2 ∧ score 60 2 62 = 1/2 := by norm_num [score]

/-- 14.5. Le même état observé impose deux vitesses incompatibles. -/
theorem hidden_state :
    let observe := fun z : ℝ × ℝ => z.1
    let velocity := fun z : ℝ × ℝ => -z.1 + z.2
    observe (1,1) = observe (1,-1) ∧ velocity (1,1) = 0 ∧ velocity (1,-1) = -2 ∧
    (¬ ∃ f : ℝ → ℝ, ∀ z, f (observe z) = velocity z) ∧
    (¬ ∃ g : ℝ → Prop, ∀ z, g (observe z) ↔ 0 ≤ z.2) := by
  dsimp
  refine ⟨rfl, by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨f,h⟩
    linarith [h (1,1),h (1,-1)]
  · rintro ⟨g,h⟩
    have pos := (h (1,1)).mpr (by norm_num)
    have neg := (h (1,-1)).mp pos
    norm_num at neg

end TST.ReconstructionExamples
