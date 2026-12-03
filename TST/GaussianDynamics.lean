module

public import TST.StatisticalGeometry
public import TST.Generator
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
namespace TST.GaussianDynamics
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 12.10. La covariance prescrite annule le membre droit de Lyapunov,
pour chaque choix de la partie antisymétrique de la dérive. -/
theorem lyapunov (C J R : Matrix ι ι ℝ) (pos : C.PosDef)
    (skew : Jᵀ = -J) (sym : Rᵀ = R) :
    let A := (J-R)*C⁻¹
    A*C + C*Aᵀ + (R+R) = 0 := by
  intro A
  have inv := (isUnit_iff_isUnit_det C).mp pos.isUnit
  have left : A*C = J-R := nonsing_inv_mul_cancel_right C _ inv
  have tr := congrArg transpose left
  have hc : Cᵀ = C := by simpa using pos.isHermitian.eq
  simp only [transpose_mul,transpose_sub,hc,skew,sym] at tr
  rw [left,tr]
  abel

/-- Facteur canonique du bruit pour une dissipation positive. -/
theorem noise_factor (R : Matrix ι ι ℝ) (hr : R.PosSemidef) :
    let S := CFC.sqrt (R+R)
    S * Sᵀ = R+R := by
  intro S
  have self : Sᴴ = S := (CFC.sqrt_nonneg (R+R)).isSelfAdjoint
  have tr : Sᵀ = S := by simpa using self
  rw [tr]
  exact CFC.sqrt_mul_sqrt_self _ (hr.add hr).nonneg

/-- 12.11. Correction quadratique pour toute factorisation du bruit S Sᵀ = 2 R. -/
theorem trace_correction {j : Type*} [Fintype j] (S : Matrix ι j ℝ)
    (K R : Matrix ι ι ℝ) (factor : S * Sᵀ = R+R) :
    (∑ l, (S.col l) ⬝ᵥ (K *ᵥ S.col l)) / 2 = (R*K).trace := by
  rw [← TST.Generator.diffusion_trace, factor, add_mul, trace_add]
  ring

/-- Moment quadratique centré d'une gaussienne, par intégration des covariances. -/
theorem quadratic_mean (μ : EuclideanSpace ℝ ι) (C Q : Matrix ι ι ℝ)
    (hC : C.PosSemidef) :
    (∫ x, (WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
      (Q *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)) ∂multivariateGaussian μ C) = (Q*C).trace := by
  let P := multivariateGaussian μ C
  let z := fun (x : EuclideanSpace ℝ ι) (i : ι) => x i - μ i
  have mean (i : ι) : (∫ x : EuclideanSpace ℝ ι, x i ∂P) = μ i := by
    have mp := measurePreserving_eval_multivariateGaussian (μ := μ) (i := i) hC
    have e := integral_map (μ := P) mp.measurable.aemeasurable (f := id)
      (by exact stronglyMeasurable_id.aestronglyMeasurable)
    rw [mp.map_eq] at e
    simp only [id_eq, integral_id_gaussianReal] at e
    exact e.symm
  have moment i j : (∫ x, z x i * z x j ∂P) = C j i := by
    have e := covariance_eval_multivariateGaussian (μ := μ) hC j i
    change (∫ x, (x j - ∫ y : EuclideanSpace ℝ ι, y j ∂P) * (x i - ∫ y : EuclideanSpace ℝ ι, y i ∂P) ∂P) = _ at e
    rw [mean j,mean i] at e
    simpa only [z,mul_comm] using e
  have lp i : MemLp (fun x => z x i) 2 P := by
    have mp := measurePreserving_eval_multivariateGaussian (μ := μ) (i := i) hC
    exact ((memLp_id_gaussianReal 2).comp_measurePreserving mp).sub (memLp_const (μ i))
  have hi i j : Integrable (fun x => Q i j * (z x i * z x j)) P :=
    ((lp i).integrable_mul (lp j)).const_mul _
  have expand (x : EuclideanSpace ℝ ι) :
      (WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ (Q *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)) =
      ∑ i, ∑ j, Q i j * (z x i * z x j) := by
    simp [dotProduct,mulVec,Finset.mul_sum,z,mul_left_comm]
  simp_rw [expand]
  change (∫ x, ∑ i, ∑ j, Q i j * (z x i * z x j) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,moment,Matrix.mul_apply,diag_apply]

theorem stationary_power (μ : EuclideanSpace ℝ ι) (C R : Matrix ι ι ℝ) (pos : C.PosDef) :
    let K := C⁻¹
    let τ := fun x => K *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)
    (∫ x, τ x ⬝ᵥ (R *ᵥ τ x) ∂multivariateGaussian μ C) = (R*K).trace := by
  intro K τ
  have eq (x) : τ x ⬝ᵥ (R *ᵥ τ x) = (WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
      ((Kᵀ*R*K) *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  simp_rw [eq]
  rw [quadratic_mean μ _ _ pos.posSemidef, show Kᵀ = K by simpa [K] using pos.inv.isHermitian.eq,
    nonsing_inv_mul_cancel_right C _ ((isUnit_iff_isUnit_det C).mp pos.isUnit),trace_mul_comm]

theorem equilibrium_energy (μ : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (pos : C.PosDef) :
    (∫ x, StatisticalGeometry.energy C⁻¹ (WithLp.ofLp x - WithLp.ofLp μ)
      ∂multivariateGaussian μ C) = Fintype.card ι / 2 := by
  simp only [StatisticalGeometry.energy,integral_div]
  rw [quadratic_mean μ _ _ pos.posSemidef,nonsing_inv_mul C ((isUnit_iff_isUnit_det C).mp pos.isUnit)]
  simp

/-- La positivité stricte du débit moyen utilise une dimension non nulle. -/
theorem input_pos [Nonempty ι] (C R : Matrix ι ι ℝ) (pos : C.PosDef) (hr : R.PosDef) :
    0 < (R*C⁻¹).trace := by
  let S := CFC.sqrt R
  have hs : IsUnit S := (CFC.isUnit_sqrt_iff R hr.posSemidef.nonneg).mpr hr.isUnit
  have self : Sᴴ = S := (CFC.sqrt_nonneg R).isSelfAdjoint
  have square : S*S = R := CFC.sqrt_mul_sqrt_self R hr.posSemidef.nonneg
  have inj : Function.Injective S.mulVec := by
    intro x y he
    have e := congrArg (S⁻¹ *ᵥ ·) he
    simpa [mulVec_mulVec,nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hs)] using e
  have e := (pos.inv.conjTranspose_mul_mul_same inj).trace_pos
  rwa [self,trace_mul_cycle,square] at e

/-- 12.12 sur une fenêtre générale de bilan moyen complet. -/
theorem mean_ratio (s₀ s₁ input resolved : ℝ) (balance : s₁-s₀ = input-resolved)
    (positive : 0 < resolved) :
    s₁-s₀ = (input/resolved-1)*resolved := by
  rw [sub_mul,div_mul_cancel₀ _ positive.ne',one_mul,balance]

theorem window_ratio (s diss : ℝ → ℝ) (input a b : ℝ)
    (rate : ∀ t ∈ Set.uIcc a b, HasDerivAt s (input - diss t) t)
    (hi : IntervalIntegrable diss volume a b) (positive : 0 < ∫ t in a..b, diss t) :
    s b - s a = (((b-a)*input)/(∫ t in a..b, diss t)-1)*(∫ t in a..b, diss t) := by
  apply mean_ratio _ _ _ _ _ positive
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt rate
    ((intervalIntegrable_const (a := a) (b := b) (μ := volume)).sub hi)
  rw [← h,intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,smul_eq_mul]

theorem stationary_ratio [Nonempty ι] (μ : EuclideanSpace ℝ ι) (C R : Matrix ι ι ℝ)
    (pos : C.PosDef) (hr : R.PosDef) {a b : ℝ} (ht : a < b) :
    let τ := fun x => C⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)
    let resolved := ∫ _ in a..b, ∫ x, τ x ⬝ᵥ (R *ᵥ τ x) ∂multivariateGaussian μ C
    0 < resolved ∧ (∫ _ in a..b, (R*C⁻¹).trace) / resolved = 1 := by
  intro τ resolved
  have eq : resolved = (b-a)*(R*C⁻¹).trace := by
    dsimp only [resolved,τ]
    rw [stationary_power μ C R pos, intervalIntegral.integral_const,smul_eq_mul]
  rw [eq, intervalIntegral.integral_const,smul_eq_mul]
  have h := mul_pos (sub_pos.mpr ht) (input_pos C R pos hr)
  exact ⟨h,div_self h.ne'⟩
open Set
/-- Intégration de la borne spectrale sur la dissipation sans entrée. -/
theorem decay {h d : ℝ → ℝ} {l T : ℝ} (hT : 0 ≤ T)
    (rate : ∀ s ∈ Icc 0 T, HasDerivAt h (-d s) s)
    (coercive : ∀ s ∈ Icc 0 T, 2*l*h s ≤ d s) :
    h T ≤ Real.exp (-2*l*T)*h 0 := by
  let f := fun t => Real.exp (2*l*t)*h t
  have df (s) (hs : s ∈ Icc 0 T) : HasDerivAt f
      (Real.exp (2*l*s)*(2*l*h s-d s)) s := by
    convert (((hasDerivAt_id s).const_mul (2*l)).exp.mul (rate s hs)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => (df s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (coercive s (interior_subset hs))))
  have e := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [f,mul_zero,Real.exp_zero,one_mul] at e
  rw [show -2*l*T = -(2*l*T) by ring,Real.exp_neg,← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using e)

end TST.GaussianDynamics
