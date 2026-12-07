module

public import TSTVectorBrownian
public import TST.Wasserstein

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder
variable {d : ℕ}

private lemma isotropic_drift (r : ℝ) (H : Space d → ℝ) :
    matrixDrift 0 (r • (1 : Matrix (Fin d) (Fin d) ℝ)) H = fun x => (-r) • gradient H x := by
  funext x
  simp [matrixDrift]

private lemma isotropic_jacobian {H : Space d → ℝ} (reg : ContDiff ℝ 2 H) {r m : ℝ} (hr : 0 < r)
    (hess : ∀ x v, m * ‖v‖^2 ≤ ⟪v, fderiv ℝ (gradient H) x v⟫) :
    let b := matrixDrift 0 (r • (1 : Matrix (Fin d) (Fin d) ℝ)) H
    Differentiable ℝ b ∧ ∀ x v, ⟪v, fderiv ℝ b x v⟫ ≤ -(r*m) * ‖v‖^2 := by
  rw [isotropic_drift]
  have grad : Differentiable ℝ (gradient H) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.differentiable.comp
      ((reg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero)
  refine ⟨grad.const_smul (-r), fun x v => ?_⟩
  change ⟪v, fderiv ℝ ((-r) • gradient H) x v⟫ ≤ _
  rw [((grad x).hasFDerivAt.const_smul (-r)).fderiv]
  simp only [smul_apply, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (hess x v) hr.le]

/-- Corollary 16.3. For zero skew part and mobility rI, the law contracts to
Gibbs in W₂ at rate rm. Every invariant probability of finite second moment is Gibbs. -/
theorem strongly_convex_langevin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Space d → ℝ} (reg : ContDiff ℝ 2 H) {K : ℝ≥0} (lip : LipschitzWith K (gradient H))
    {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hess : ∀ x v, m * ‖v‖^2 ≤ ⟪v, fderiv ℝ (gradient H) x v⟫)
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (W : ℝ≥0 → Ω → Space d) (mw : ∀ t, Measurable (W t))
    (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P)
    (q : Measure (Space d)) [IsProbabilityMeasure q] (moment_q : MemLp id 2 q) :
    let R := r • (1 : Matrix (Fin d) (Fin d) ℝ)
    let S := Real.sqrt (2*r) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let hb := (toEuclideanCLM (𝕜 := ℝ) (0-R)).lipschitzWith.comp lip
    let evolve (ρ : Measure (Space d)) (t : ℝ≥0) :=
      (ρ.prod P).map (fun p => drivenPath hb (factoredDriver S W cw p.2) p.1 t)
    (∀ t, evolve (gibbs H Z) t = gibbs H Z) ∧
    (∀ t, wasserstein₂ (evolve q t) (gibbs H Z) ≤ ENNReal.ofReal (Real.exp (-(r*m)*t)) *
      wasserstein₂ q (gibbs H Z)) ∧ ((∀ t, evolve q t = q) → q = gibbs H Z) := by
  intro R S hb evolve
  have cov : S * S.transpose = (2 : ℝ) • R := by
    simp only [S, R, Matrix.transpose_smul, transpose_one, Matrix.smul_mul, one_mul, smul_smul,
      Real.mul_self_sqrt (show 0 ≤ 2*r by positivity)]
  have gp : IsProbabilityMeasure (gibbs H Z) := gibbs_probability mass hz
  have invariant (t) : evolve (gibbs H Z) t = gibbs H Z := gibbs_transition_invariant W 0 R S cov
    (by simp) (reg.of_le (by norm_num)) lip hz mass moment mw cw w₀ bm joint t
  have finite : wasserstein₂ q (gibbs H Z) < ⊤ := wasserstein₂_lt_top moment_q
    ((memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
      (gibbs_second_moment reg.continuous hz moment))
  have mz : Measurable (factoredDriver S W cw) := ContinuousMap.measurable_iff_eval.mpr fun s =>
    (toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp (mw s.toNNReal)
  obtain ⟨db, jac⟩ := isotropic_jacobian reg hr hess
  have bound (t : ℝ≥0) : wasserstein₂ (evolve q t) (gibbs H Z) ≤
      ENNReal.ofReal (Real.exp (-(r*m)*t)) * wasserstein₂ q (gibbs H Z) := by
    let c : ℝ≥0 := ⟨Real.exp (-(r*m)*t), (Real.exp_pos _).le⟩
    let F (p : Space d × Ω) := drivenPath hb (factoredDriver S W cw p.2) p.1 t
    let G (p : Space d × Ω) := (p.1, factoredDriver S W cw p.2)
    have mG : Measurable G := measurable_fst.prodMk (mz.comp measurable_snd)
    have mF : Measurable F := by
      change Measurable ((fun p : Space d × C(ℝ, Space d) => drivenPath hb p.2 p.1 t) ∘ G)
      exact (measurable_endpoint hb t).comp mG
    have step := wasserstein₂_shared_noise (μ := q) (ν := gibbs H Z) P F mF c
      (fun ω x y => drivenPath_contraction hb (mul_pos hr hm) db jac (factoredDriver S W cw ω) x y t)
    change wasserstein₂ (evolve q t) (evolve (gibbs H Z) t) ≤ _ at step
    rw [invariant] at step
    rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  refine ⟨invariant, bound, fun stationary => eq_of_wasserstein₂_zero ?_⟩
  by_contra ne
  have atOne := bound 1
  rw [stationary 1] at atOne
  have small : ENNReal.ofReal (Real.exp (-(r*m)*(1 : ℝ≥0))) < 1 := by
    simp [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, mul_pos hr hm]
  exact (not_lt_of_ge atOne) (by simpa only [one_mul] using ENNReal.mul_lt_mul_left ne finite.ne small)

end TST.Langevin
