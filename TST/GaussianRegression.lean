module

public import TST.StatisticalGeometry
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
namespace TST.GaussianRegression
open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "E(" i ")" => EuclideanSpace ℝ i

def join (x : E(I)) (y : E(J)) : E(I ⊕ J) := toLp 2 (Sum.elim (ofLp x) (ofLp y))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem continuous_join : Continuous (fun p : E(I) × E(J) => join p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro (i | j)
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

variable (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
local notation "Σ" => fromBlocks A B Bᵀ D
local notation "S" => D - Bᵀ * A⁻¹ * B
def slope := (Bᵀ * A⁻¹).toEuclideanLin.toContinuousLinearMap
local notation "L" => slope A B

def regressionMean (a : E(I)) (b : E(J)) (x : E(I)) := b + L (x - a)

omit [DecidableEq J] in
theorem mean_derivative (a : E(I)) (b : E(J)) (x : E(I)) :
    HasFDerivAt (regressionMean A B a b) L x := by
  change HasFDerivAt (fun z => b + L (z - a)) L x
  simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
    (((L).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)).const_add b)

theorem residual_pos (h : (Σ).PosDef) : (S).PosDef := by
  have ha : A.PosDef := h.submatrix Sum.inl_injective
  let _ := ha.isUnit.invertible
  have semi : (S).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ B D ha).mp (by simpa using h.posSemidef)
  apply semi.posDef_iff_isUnit.mpr
  simpa [invOf_eq_nonsing_inv] using isUnit_fromBlocks_iff_of_invertible₁₁.mp h.isUnit

theorem precision_blocks (h : (Σ).PosDef) :
    (Σ⁻¹.toBlocks₂₂)⁻¹ = S ∧ -(Σ⁻¹.toBlocks₂₂)⁻¹ * Σ⁻¹.toBlocks₂₁ = Bᵀ * A⁻¹ := by
  have ha : A.PosDef := h.submatrix Sum.inl_injective
  have hs := (residual_pos A B D h).isUnit
  let _ := ha.isUnit.invertible
  let _ : Invertible (D - Bᵀ * ⅟A * B) := by rw [invOf_eq_nonsing_inv]; exact hs.invertible
  let _ := h.isUnit.invertible
  have eqn := invOf_fromBlocks₁₁_eq A B Bᵀ D
  simp only [invOf_eq_nonsing_inv] at eqn
  rw [eqn]
  simp only [toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul,
    true_and, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs),
    ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)]

private theorem inner_join (T : Matrix J I ℝ) (x u : E(I)) (z v : E(J)) :
    ⟪join x (T.toEuclideanLin x + z), join u v⟫ =
      ⟪x, u + Tᵀ.toEuclideanLin v⟫ + ⟪z,v⟫ := by
  change (Sum.elim (ofLp u) (ofLp v)) ⬝ᵥ
      Sum.elim (ofLp x) (T *ᵥ ofLp x + ofLp z) =
    (ofLp u + Tᵀ *ᵥ ofLp v) ⬝ᵥ ofLp x + ofLp v ⬝ᵥ ofLp z
  rw [sumElim_dotProduct_sumElim, dotProduct_add, add_dotProduct, dotProduct_mulVec,
    ← mulVec_transpose]
  ring

/-- 15.4. Génération de la loi jointe par la marginale et un résidu gaussien
indépendant. La moyenne du second facteur incorpore l'ordonnée à l'origine. -/
theorem joint_law (h : (Σ).PosDef) (a : E(I)) (b : E(J)) :
    ((multivariateGaussian a A).prod (multivariateGaussian (b - L a) S)).map
      (fun p => join p.1 (L p.1 + p.2)) = multivariateGaussian (join a b) Σ := by
  have ha : A.PosDef := h.submatrix Sum.inl_injective
  let _ := ha.isUnit.invertible
  have hs := residual_pos A B D h
  have sym : A⁻¹ᵀ = A⁻¹ := by simpa using ha.inv.isHermitian.eq
  have meas : Measurable (fun p : E(I) × E(J) => join p.1 (L p.1 + p.2)) :=
    (continuous_join.comp (continuous_fst.prodMk (((L).continuous.comp continuous_fst).add
      continuous_snd))).measurable
  apply Measure.ext_of_charFun
  funext t
  let u := toLp 2 (fun i : I => t (.inl i))
  let v := toLp 2 (fun j : J => t (.inr j))
  have split : t = join u v := by ext (i | j) <;> rfl
  rw [split]
  let w := u + (Bᵀ * A⁻¹)ᵀ.toEuclideanLin v
  have factor : charFun (((multivariateGaussian a A).prod
      (multivariateGaussian (b - L a) S)).map (fun p => join p.1 (L p.1 + p.2))) (join u v) =
      charFun (multivariateGaussian a A) w * charFun (multivariateGaussian (b - L a) S) v := by
    rw [charFun_apply, integral_map meas.aemeasurable (by fun_prop), charFun_apply, charFun_apply,
      ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    exact congrArg (fun q : ℝ => Complex.exp (q * Complex.I)) (inner_join _ _ _ _ _)
  have quad : (ofLp (join u v)) ⬝ᵥ (Σ *ᵥ ofLp (join u v)) =
      ofLp w ⬝ᵥ (A *ᵥ ofLp w) + ofLp v ⬝ᵥ (S *ᵥ ofLp v) := by
    have e := schur_complement_eq₁₁ B D (ofLp u) (ofLp v) ha.isHermitian
    change (Sum.elim (ofLp u) (ofLp v)) ⬝ᵥ (Σ *ᵥ Sum.elim (ofLp u) (ofLp v)) =
      (ofLp u + (Bᵀ * A⁻¹)ᵀ *ᵥ ofLp v) ⬝ᵥ (A *ᵥ (ofLp u + (Bᵀ * A⁻¹)ᵀ *ᵥ ofLp v)) + _
    rw [transpose_mul, sym, transpose_transpose]
    simpa only [star_trivial, conjTranspose_eq_transpose_of_trivial, ← dotProduct_mulVec] using e
  have centers : ⟪join u v, join a b⟫ = ⟪w,a⟫ + ⟪v,b - L a⟫ := by
    rw [real_inner_comm (join a b), real_inner_comm a, real_inner_comm (b - L a)]
    have shift : (Bᵀ * A⁻¹).toEuclideanLin a + (b - L a) = b := by
      change L a + (b - L a) = b
      abel
    simpa only [shift] using inner_join (Bᵀ * A⁻¹) a u (b - L a) v
  rw [factor, charFun_multivariateGaussian ha.posSemidef, charFun_multivariateGaussian hs.posSemidef,
    charFun_multivariateGaussian h.posSemidef, ← Complex.exp_add, centers, quad]
  push_cast
  ring_nf

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- La famille des lois conditionnelles définit un noyau mesurable en x. -/
theorem conditional_measurable (a : E(I)) (b : E(J)) :
    Measurable (fun x => multivariateGaussian (regressionMean A B a b x) S) := by
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hm : Continuous (regressionMean A B a b) :=
    continuous_iff_continuousAt.mpr fun x => (mean_derivative A B a b x).continuousAt
  have hmz : Measurable (fun p : E(I) × E(J) => regressionMean A B a b p.1 + R p.2) :=
    ((hm.comp continuous_fst).add (R.continuous.comp continuous_snd)).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have eqn (x : E(I)) := Measure.map_apply
    (μ := stdGaussian E(J)) (measurable_const.add R.continuous.measurable :
      Measurable (fun z => regressionMean A B a b x + R z)) hs
  have sections : (fun x => multivariateGaussian (regressionMean A B a b x) S s) =
      fun x => stdGaussian E(J) (Prod.mk x ⁻¹' (fun p : E(I) × E(J) =>
        regressionMean A B a b p.1 + R p.2) ⁻¹' s) := by
    funext x
    exact eqn x
  rw [sections]
  exact measurable_measure_prodMk_left (ν := stdGaussian E(J)) (hmz hs)

/-- Désintégration sur tout ensemble mesurable. Chaque section à x fixé est
mesurée par la gaussienne de moyenne m(x) et de covariance de Schur S. -/
theorem conditional_law (h : (Σ).PosDef) (a : E(I)) (b : E(J))
    (s : Set (E(I ⊕ J))) (hs : MeasurableSet s) :
    multivariateGaussian (join a b) Σ s =
      ∫⁻ x, multivariateGaussian (regressionMean A B a b x) S
        ((join x) ⁻¹' s) ∂multivariateGaussian a A := by
  have meas : Measurable (fun p : E(I) × E(J) => join p.1 (L p.1 + p.2)) :=
    (continuous_join.comp (continuous_fst.prodMk (((L).continuous.comp continuous_fst).add
      continuous_snd))).measurable
  rw [← joint_law A B D h a b, Measure.map_apply meas hs, Measure.prod_apply (meas hs)]
  apply lintegral_congr
  intro x
  have sectionMeas : MeasurableSet ((join x) ⁻¹' s) :=
    (continuous_join.comp ((continuous_const (y := x)).prodMk continuous_id)).measurable hs
  let R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have shiftMeas (c : E(J)) : Measurable (fun z => c + R z) :=
    measurable_const.add R.continuous.measurable
  unfold multivariateGaussian
  rw [Measure.map_apply (shiftMeas _) (measurable_prodMk_left (meas hs)),
    Measure.map_apply (shiftMeas _) sectionMeas]
  apply congrArg ((stdGaussian E(J)) ·)
  ext z
  change join x (L x + ((b - L a) + R z)) ∈ s ↔ join x (regressionMean A B a b x + R z) ∈ s
  have eqn : L x + (b - L a + R z) = regressionMean A B a b x + R z := by
    simp only [regressionMean, map_sub]
    abel
  rw [eqn]

end TST.GaussianRegression
