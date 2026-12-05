module

public import TST.LangevinMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Filter Set Matrix Finset
open scoped NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {d n : ℕ}

private theorem expand_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Space d →L[ℝ] F) (v : Space d) :
    l v = ∑ i, v i • l (coord i) := by
  have e : ∑ i, v i • coord i = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, coord] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  calc
    l v = l (∑ i, v i • coord i) := congrArg l e.symm
    _ = _ := by simp

theorem gradient_coordinate (H : Space d → ℝ) (x : Space d) (i : Fin d) :
    gradient H x i = partialD i H x := by
  calc
    _ = ⟪gradient H x, coord i⟫ := by simp only [coord, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    _ = _ := inner_gradient_left

/-- The generator on observed coordinates equals the coordinate-free Itô drift,
for any rectangular noise factor whose covariance is 2R. -/
theorem ito_generator (J R : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin n) ℝ)
    (cov : S * S.transpose = (2 : ℝ) • R) (H f : Space d → ℝ)
    (hf : ContDiff ℝ 2 f) (x : Space d) :
    fderiv ℝ f x ((Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R)) (gradient H x)) +
      (1/2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ f) x (WithLp.toLp 2 (S.col k))
        (WithLp.toLp 2 (S.col k)) = langevinGenerator J R H f x := by
  let Q := fderiv ℝ (fderiv ℝ f) x
  have second (i j : Fin d) : partialD j (partialD i f) x = Q (coord j) (coord i) := by
    have df := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
    unfold partialD
    rw [fderiv_clm_apply (df x) (differentiableAt_const (c := coord i))]
    simp [Q]
  have drift (i : Fin d) : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R)) (gradient H x)) i =
      ∑ j, (J i j - R i j) * partialD j H x := by
    simp [ofLp_toEuclideanCLM, mulVec, dotProduct, gradient_coordinate, sub_mul, sum_sub_distrib]
  have col (k : Fin n) : Q (WithLp.toLp 2 (S.col k)) (WithLp.toLp 2 (S.col k)) =
      ∑ i, ∑ j, (S i k * S j k) * Q (coord j) (coord i) := by
    let v : Space d := WithLp.toLp 2 (S.col k)
    rw [expand_linear (Q v) v]
    apply sum_congr rfl
    intro i _
    rw [expand_linear Q v, sum_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    change S i k * (S j k * Q (coord j) (coord i)) = _
    ring
  have twice (i j : Fin d) : ∑ k, S i k * S j k = 2 * R i j :=
    congrFun (congrFun cov i) j
  change _ + (1/2 : ℝ) * ∑ k, Q _ _ = _
  simp_rw [col]
  rw [sum_comm (f := fun k i => ∑ j, (S i k * S j k) * Q (coord j) (coord i))]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin d)))
    (f := fun k j => (_ * S j k) * Q (coord j) _), ← sum_mul, twice]
  rw [expand_linear (fderiv ℝ f x), mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [drift, smul_eq_mul, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [second]
  unfold partialD
  ring

/-- The uncentered compensated observable used in the forward equation. -/
def compensated (L : (Space d → ℝ) → Space d → ℝ) (f : Space d → ℝ)
    {Ω : Type*} (X : ℝ → Ω → Space d) (t : ℝ≥0) (ω : Ω) :=
  f (X t ω) - ∫ s in 0..(t : ℝ), L f (X s ω)

theorem compensated_bound (J R : Matrix (Fin d) (Fin d) ℝ) {H f : Space d → ℝ}
    (h : ContDiff ℝ 1 H) (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} (X : ℝ → Ω → Space d) (t : ℝ≥0) (ω : Ω),
      ‖compensated (langevinGenerator J R H) f X t ω‖ ≤ A + B * t := by
  obtain ⟨cl,cs⟩ := generator_test J R h hf cf
  obtain ⟨A,hA⟩ := cf.exists_bound_of_continuous hf.continuous
  obtain ⟨B,hB⟩ := cs.exists_bound_of_continuous cl
  refine ⟨A,B,(norm_nonneg _).trans (hB 0), fun X t ω => ?_⟩
  apply (norm_sub_le _ _).trans (add_le_add (hA _) ?_)
  simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (fun s _ => hB (X s ω)))

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- At time t, only the restriction of the trajectory up to t is needed to
measure the time integral in the compensator. -/
theorem compensated_adapted {fil : Filtration ℝ≥0 m} {X : ℝ → Ω → Space d}
    (ad : Adapted fil (fun t ω => X t ω)) (cx : ∀ ω, Continuous (fun s => X s ω))
    {L : (Space d → ℝ) → Space d → ℝ} {f : Space d → ℝ} (cf : Continuous f)
    (cl : Continuous (L f)) : StronglyAdapted fil (compensated L f X) := by
  intro t
  let : MeasurableSpace Ω := fil t
  let rate (s : ℝ) (ω : Ω) := L f (X (min s.toNNReal t : ℝ≥0) ω)
  have joint : Measurable (Function.uncurry rate) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => cl.comp ((cx ω).comp (NNReal.continuous_coe.comp (continuous_real_toNNReal.min continuous_const))))
      (fun s => cl.measurable.comp (ad.measurable_le (min_le_right s.toNNReal t)))
  have meas : StronglyMeasurable (fun ω => ∫ s in Ioc 0 (t : ℝ), rate s ω) :=
    joint.stronglyMeasurable.integral_prod_left'
  have eq (ω) : (∫ s in 0..(t : ℝ), L f (X s ω)) = ∫ s in Ioc 0 (t : ℝ), rate s ω := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have le : s.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr hs.2
    simp only [rate, min_eq_left le, Real.coe_toNNReal s hs.1.le]
  change StronglyMeasurable (fun ω => f (X t ω) - ∫ s in 0..(t : ℝ), L f (X s ω))
  simp_rw [eq]
  exact (cf.measurable.comp (ad t)).stronglyMeasurable.sub meas

/-- Bounded compact tests allow removal of localization by dominated
convergence on every event known at the earlier time. -/
theorem compensated_martingale_of_stopped (P : Measure Ω) [IsProbabilityMeasure P]
    (fil : Filtration ℝ≥0 m) (J R : Matrix (Fin d) (Fin d) ℝ) {H f : Space d → ℝ}
    (h : ContDiff ℝ 1 H) (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f)
    (X : ℝ → Ω → Space d) (ad : Adapted fil (fun t ω => X t ω))
    (cx : ∀ ω, Continuous (fun s => X s ω)) (τ : ℕ → Ω → ℝ≥0)
    (exhaust : ∀ t, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ τ n ω)
    (stopped : ∀ n, Martingale (fun t ω =>
      compensated (langevinGenerator J R H) f X (min t (τ n ω)) ω) fil P) :
    Martingale (compensated (langevinGenerator J R H) f X) fil P := by
  let M := compensated (langevinGenerator J R H) f X
  have ma : StronglyAdapted fil M :=
    compensated_adapted ad cx hf.continuous (generator_test J R h hf cf).1
  obtain ⟨A,B,hB,bound⟩ := compensated_bound J R h hf cf
  have mi (t) : Integrable (M t) P := Integrable.of_bound
    ((ma t).mono (fil.le t)).aestronglyMeasurable _ (ae_of_all _ (bound X t))
  have limit (t : ℝ≥0) (E : Set Ω) : Tendsto
      (fun n => ∫ ω in E, M (min t (τ n ω)) ω ∂P) atTop (𝓝 (∫ ω in E, M t ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A+B*t)
    · intro n
      exact ((stopped n).integrable t).aestronglyMeasurable.restrict
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun ω => (bound X _ ω).trans (by
        gcongr; exact_mod_cast min_le_left t (τ n ω))
    · filter_upwards [ae_restrict_of_ae (exhaust t)] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      rw [min_eq_left hn]
  refine ⟨ma, fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (fil.le s) (mi t)
    (fun _ _ _ => (mi s).integrableOn) _ (ma s).aestronglyMeasurable
  intro E hE _
  apply tendsto_nhds_unique (limit s E)
  exact (limit t E).congr (fun n => ((stopped n).setIntegral_eq hst hE).symm)

/-- Finite-horizon weak evolution follows once localized Itô martingales
have been constructed, with no separate uniform integrability hypothesis. -/
theorem weak_forward_of_stopped (P : Measure Ω) [IsProbabilityMeasure P]
    (fil : Filtration ℝ≥0 m) (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ}
    (h : ContDiff ℝ 1 H) (X : ℝ → Ω → Space d)
    (ad : Adapted fil (fun t ω => X t ω)) (cx : ∀ ω, Continuous (fun s => X s ω))
    (xm : Measurable (Function.uncurry X)) (T : ℝ)
    (moment : ∀ t ∈ Icc 0 T, Integrable (fun ω => ‖X t ω‖^2) P)
    (localIto : ∀ f, ContDiff ℝ 2 f → HasCompactSupport f →
      ∃ τ : ℕ → Ω → ℝ≥0, (∀ t, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t ≤ τ n ω) ∧
        ∀ n, Martingale (fun t ω => compensated (langevinGenerator J R H) f X
          (min t (τ n ω)) ω) fil P) :
    WeakForward (langevinGenerator J R H) T (fun t => P.map (X t)) := by
  apply langevin_marginals_weak_forward P fil X xm T moment J R h
  intro f hf cf
  obtain ⟨τ,exhaust,stopped⟩ := localIto f hf cf
  exact compensated_martingale_of_stopped P fil J R h hf cf X ad cx τ exhaust stopped

/-- A Brownian coordinate is a martingale for the supplied filtration when
its future increments are independent of that filtration's past. -/
theorem brownian_martingale (P : Measure Ω) [IsProbabilityMeasure P] (fil : Filtration ℝ≥0 m)
    (W : ℝ≥0 → Ω → ℝ) (bm : ProbabilityTheory.IsPreBrownianReal W P)
    (ad : Adapted fil W) (ind : ∀ s t, s ≤ t →
      ProbabilityTheory.Indep (MeasurableSpace.comap (W t - W s) inferInstance) (fil s) P) :
    Martingale W fil P := by
  refine ⟨fun t => (ad t).stronglyMeasurable, fun s t hst => ?_⟩
  have mi : Measurable (W t - W s) := ad.measurable.sub ad.measurable
  have center := condExp_indep_eq mi.comap_le (fil.le s)
    (show Measurable[MeasurableSpace.comap (W t - W s) inferInstance] (W t - W s) from comap_measurable _).stronglyMeasurable (ind s t hst)
  have diff := condExp_sub (bm.integrable_eval t) (bm.integrable_eval s) (fil s)
  rw [condExp_of_stronglyMeasurable (fil.le s) (ad s).stronglyMeasurable (bm.integrable_eval s)] at diff
  have zero : ∫ ω, (W t - W s) ω ∂P = 0 := by
    rw [integral_sub' (bm.integrable_eval t) (bm.integrable_eval s), bm.integral_eval, bm.integral_eval, sub_self]
  filter_upwards [center, diff] with ω hc hd
  rw [zero] at hc
  change _ = (P[W t | fil s]) ω - W s ω at hd
  exact sub_eq_zero.mp (hd.symm.trans hc)

/-- The compensated process for an affine observable is a true martingale
for the additive Langevin solution, including an integrable random initial state. -/
theorem affine_martingale (P : Measure Ω) [IsProbabilityMeasure P] (fil : Filtration ℝ≥0 m)
    (J R S : Matrix (Fin d) (Fin d) ℝ) (cov : S * S.transpose = (2 : ℝ) • R)
    (H : Space d → ℝ) (cg : Continuous (gradient H)) (l : Space d →L[ℝ] ℝ) (a : ℝ)
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (ix : Integrable ξ P)
    (W : ℝ≥0 → Ω → Space d)
    (mw : ∀ i : Fin d, Martingale (fun t ω => W t ω i) fil P)
    (X : ℝ → Ω → Space d) (cx : ∀ ω, Continuous (fun t => X t ω))
    (eq : ∀ ω (t : ℝ≥0), X t ω =
      (ξ ω + ∫ s in 0..(t : ℝ), Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R) (gradient H (X s ω))) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω)) :
    Martingale (compensated (langevinGenerator J R H) (fun x => a + l x) X) fil P := by
  let f (x : Space d) := a + l x
  let b := fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R) (gradient H x)
  let N := l.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S)
  have first : fderiv ℝ f = fun _ => l := by
    funext x
    simp [f, fderiv_const_add]
  have gen (x) : langevinGenerator J R H f x = l (b x) := by
    rw [← ito_generator J R S cov H f (contDiff_const.add l.contDiff) x, first]
    simp [b]
  have iden (t : ℝ≥0) (ω) : compensated (langevinGenerator J R H) f X t ω =
      (a + l (ξ ω)) + ∑ i, N (coord i) * W t ω i := by
    unfold compensated
    simp_rw [gen]
    rw [l.intervalIntegral_comp_comm (show IntervalIntegrable (fun s => b (X s ω)) volume 0 (t : ℝ)
      from ((Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R)).continuous.comp (cg.comp (cx ω))).intervalIntegrable _ _)]
    unfold f
    rw [eq ω t, map_add, map_add]
    have repr := expand_linear N (W t ω)
    simp only [smul_eq_mul] at repr
    change a + (l (ξ ω) + _ + N (W t ω)) - _ = _
    rw [repr]
    simp only [mul_comm (W t ω _)]
    ring
  have linear (s : Finset (Fin d)) : Martingale
      (fun t ω => ∑ i ∈ s, N (coord i) * W t ω i) fil P := by
    induction s using Finset.induction_on with
    | empty => simpa using martingale_const fil P (0 : ℝ)
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi, Pi.add_def, Pi.smul_def, smul_eq_mul] using
        ((mw i).smul (N (coord i))).add ih
  have xi : Martingale (fun (_ : ℝ≥0) ω => a + l (ξ ω)) fil P :=
    martingale_const_fun fil P (measurable_const.add (l.continuous.measurable.comp init)).stronglyMeasurable
      ((integrable_const a).add (l.integrable_comp ix))
  change Martingale (compensated (langevinGenerator J R H) f X) fil P
  rw [show compensated (langevinGenerator J R H) f X = _ from funext fun t => funext (iden t)]
  exact xi.add (linear univ)

end TST.Langevin
