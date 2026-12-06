module

public import TST.GibbsStationary
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Filter Set Topology
variable {d : ℕ}

private theorem smooth_compact_approx {f : Space d → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space d → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨g, hg, close⟩ := (hc.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  obtain ⟨r, hr, bound⟩ := hc.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : Space d) := ⟨r, r+1, hr, by linarith⟩
  refine ⟨fun x => χ x * g x, χ.contDiff.mul (hg.of_le (by norm_num)), χ.hasCompactSupport.mul_right, ?_⟩
  intro x
  have preserve : χ x * f x = f x := by
    by_cases h : x ∈ tsupport f
    · rw [χ.one_of_mem_closedBall (by simpa [χ, Metric.mem_closedBall] using bound x h), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport h]
  calc
    |χ x * g x - f x| = |χ x * (g x - f x)| := by rw [mul_sub, preserve]
    _ ≤ 1 * |g x - f x| := by rw [abs_mul, abs_of_nonneg χ.nonneg]; gcongr; exact χ.le_one
    _ ≤ ε := by simpa [Real.dist_eq] using (close x).le

private theorem pairing_close {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    {f g : Space d → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {ε : ℝ}
    (close : ∀ x, |f x - g x| ≤ ε) : |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x)
      (ae_of_all _ fun x => close x))

/-- Compact C² tests distinguish any two Euclidean probability laws. -/
theorem measure_eq_of_compact_tests {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (equal : ∀ g : Space d → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      (∫ x, g x ∂μ) = ∫ x, g x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  by_contra ne
  let δ := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨g, hg, hc, close⟩ := smooth_compact_approx f.continuous f.hasCompactSupport
    (show 0 < δ / 3 by positivity)
  have a := pairing_close (μ := μ) (hg.continuous.integrable_of_hasCompactSupport hc) f.integrable close
  have b := pairing_close (μ := ν) (hg.continuous.integrable_of_hasCompactSupport hc) f.integrable close
  rw [← equal g hg hc] at b
  have bound := abs_sub_le (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, f x ∂ν)
  rw [abs_sub_comm (∫ x, f x ∂μ) (∫ x, g x ∂μ)] at bound
  change δ ≤ _ at bound
  linarith

variable {L : (Space d → ℝ) → Space d → ℝ} {T : ℝ} {ρ ν : ℝ → Measure (Space d)}

/-- Every weak solution has continuous expectations for continuous compactly supported tests. -/
theorem WeakForward.continuousOn_pairing (forward : WeakForward L T ρ)
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (fun s => ∫ x, f x ∂ρ s) (Icc 0 T) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨g, hg, gc, close⟩ := smooth_compact_approx hf hc (show 0 < ε/4 by positivity)
  have prob (s) (hs : s ∈ Icc 0 T) := (forward s hs).1
  have near (s) (hs : s ∈ Icc 0 T) :
      |(∫ x, g x ∂ρ s) - ∫ x, f x ∂ρ s| ≤ ε/4 := by
    have := prob s hs
    exact pairing_close (hg.continuous.integrable_of_hasCompactSupport gc)
      (hf.integrable_of_hasCompactSupport hc) close
  have hT := ht.1.trans ht.2
  have eq (s) (hs : s ∈ Icc 0 T) := ((forward s hs).2.2 g hg gc).2
  have cont := intervalIntegral.continuousOn_primitive_interval'
    (((forward T ⟨hT, le_rfl⟩).2.2 g hg gc).1) Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT] at cont
  have c : ContinuousOn (fun s => ∫ x, g x ∂ρ s) (Icc 0 T) :=
    (continuousOn_const.add cont).congr eq
  obtain ⟨δ, hδ, nd⟩ := Metric.continuousWithinAt_iff.mp (c t ht) (ε/4) (by positivity)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have n := nd hs hst
  simp only [Real.dist_eq] at n ⊢
  have a := abs_sub_le (∫ x, f x ∂ρ s) (∫ x, g x ∂ρ s) (∫ x, g x ∂ρ t)
  rw [abs_sub_comm (∫ x, f x ∂ρ s) (∫ x, g x ∂ρ s)] at a
  linarith [near s hs, near t ht, abs_sub_le (∫ x, f x ∂ρ s) (∫ x, g x ∂ρ t) (∫ x, f x ∂ρ t)]

/-- Classical time derivative of the weak pairing, including one-sided endpoints. -/
theorem WeakForward.hasDerivWithinAt_pairing (forward : WeakForward L T ρ)
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (cl : Continuous (L f)) (lc : HasCompactSupport (L f)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x, f x ∂ρ s) (∫ x, L f x ∂ρ t) (Icc 0 T) t := by
  have c := forward.continuousOn_pairing cl lc
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have der := intervalIntegral.integral_hasDerivWithinAt_right
    (((forward t ht).2.2 f hf hc).1) (c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (c t ht)
    (s := Icc 0 T)
  exact (der.const_add _).congr (fun s hs => ((forward s hs).2.2 f hf hc).2)
    (((forward t ht).2.2 f hf hc).2)

/-- Gibbs-started weak marginals have zero initial rate on each compact C² observable. -/
theorem gibbs_initial_pairing_derivative (J R : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) {H f : Space d → ℝ} (reg : ContDiff ℝ 1 H)
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z) (hT : 0 ≤ T)
    (forward : WeakForward (langevinGenerator J R H) T ρ) (initial : ρ 0 = gibbs H Z)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HasDerivWithinAt (fun s => ∫ x, f x ∂ρ s) 0 (Icc 0 T) 0 := by
  obtain ⟨cl, lc⟩ := generator_test J R reg hf hc
  have der := forward.hasDerivWithinAt_pairing hf hc cl lc (t := 0) ⟨le_rfl, hT⟩
  rwa [initial, gibbs_generator_zero J R skew reg hz mass hf hc] at der

open scoped BoundedContinuousFunction

/-- A spatially compact C² test whose time derivative exists in the uniform norm. -/
structure BackwardTest (d : ℕ) (T : ℝ) where
  value : ℝ → Space d →ᵇ ℝ
  velocity : ℝ → Space d →ᵇ ℝ
  smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (value t : Space d → ℝ)
  compact : ∀ t ∈ Icc 0 T, HasCompactSupport (value t : Space d → ℝ)
  timeDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt value (velocity t) (Icc 0 T) t
  velocity_compact : ∀ t ∈ Icc 0 T, HasCompactSupport (velocity t : Space d → ℝ)

/-- Uniform convergence of the integrands and continuity of the limiting test's
expectation suffice even when the measure also varies. -/
private theorem moving_pairing_tendsto (forward : WeakForward L T ρ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {l : Filter ℝ} (hl : l ≤ 𝓝[Icc 0 T] t)
    {v : ℝ → Space d →ᵇ ℝ} {w : Space d →ᵇ ℝ} (hv : Tendsto v l (𝓝 w))
    (hw : HasCompactSupport (w : Space d → ℝ)) :
    Tendsto (fun s => ∫ x, v s x ∂ρ s) l (𝓝 (∫ x, w x ∂ρ t)) := by
  have fixed := (forward.continuousOn_pairing w.continuous hw t ht).mono_left hl
  have delta : Tendsto (fun s => (∫ x, v s x ∂ρ s) - ∫ x, w x ∂ρ s) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_iff_norm_sub_tendsto_zero.mp hv)
    filter_upwards [hl self_mem_nhdsWithin] with s hs
    have := (forward s hs).1
    exact pairing_close (BoundedContinuousFunction.integrable _ _)
      (BoundedContinuousFunction.integrable _ _) (fun x => (v s - w).norm_coe_le_norm x)
  simpa only [zero_add, sub_add_cancel] using delta.add fixed

/-- Product rule for a time-dependent test along any weak probability flow. -/
theorem WeakForward.backward_test_derivative (forward : WeakForward L T ρ)
    (u : BackwardTest d T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (cl : Continuous (L (u.value t))) (lc : HasCompactSupport (L (u.value t))) :
    HasDerivWithinAt (fun s => ∫ x, u.value s x ∂ρ s)
      (∫ x, u.velocity t x + L (u.value t) x ∂ρ t) (Icc 0 T) t := by
  have := (forward t ht).1
  rw [integral_add (BoundedContinuousFunction.integrable _ _) (cl.integrable_of_hasCompactSupport lc),
    hasDerivWithinAt_iff_tendsto_slope]
  have changeTest := moving_pairing_tendsto forward ht (nhdsWithin_mono _ sdiff_subset)
    (hasDerivWithinAt_iff_tendsto_slope.mp (u.timeDeriv t ht)) (u.velocity_compact t ht)
  have changeLaw := hasDerivWithinAt_iff_tendsto_slope.mp
    (forward.hasDerivWithinAt_pairing (u.smooth t ht) (u.compact t ht) cl lc ht)
  apply (changeTest.add changeLaw).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have := (forward s hs.1).1
  simp only [slope_def_module, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    integral_const_mul, integral_sub (BoundedContinuousFunction.integrable _ _)
      (BoundedContinuousFunction.integrable _ _)]
  ring

/-- Error in the backward equation for a time-dependent test. -/
def BackwardTest.residual (u : BackwardTest d T) (L : (Space d → ℝ) → Space d → ℝ)
    (t : ℝ) (x : Space d) := u.velocity t x + L (u.value t) x

/-- Two flows with the same initial law differ on a terminal observable by at most
twice the terminal approximation error plus twice the accumulated uniform residual. -/
theorem weak_forward_comparison (hρ : WeakForward L T ρ) (hν : WeakForward L T ν)
    (initial : ρ 0 = ν 0) (hT : 0 ≤ T) (u : BackwardTest d T)
    (regular : ∀ s ∈ Icc 0 T, Continuous (L (u.value s)) ∧ HasCompactSupport (L (u.value s)))
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {δ ε : ℝ} (terminal : ∀ x, |u.value T x - f x| ≤ δ)
    (defect : ∀ s ∈ Icc 0 T, ∀ x, |u.residual L s x| ≤ ε) :
    |(∫ x, f x ∂ρ T) - ∫ x, f x ∂ν T| ≤ 2 * δ + 2 * T * ε := by
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have estimate {η : ℝ → Measure (Space d)} (flow : WeakForward L T η) :
      |(∫ x, f x ∂η T) - ∫ x, u.value 0 x ∂η 0| ≤ δ + T * ε := by
    have dtest (s) (hs : s ∈ Icc 0 T) :=
      flow.backward_test_derivative u hs (regular s hs).1 (regular s hs).2
    have rate (s) (hs : s ∈ Ico 0 T) : ‖∫ x, u.residual L s x ∂η s‖ ≤ ε := by
      have := (flow s (Ico_subset_Icc_self hs)).1
      simpa using norm_integral_le_of_norm_le_const (μ := η s) (f := u.residual L s)
        (ae_of_all _ (defect s (Ico_subset_Icc_self hs)))
    have span := norm_image_sub_le_of_norm_deriv_le_segment' dtest rate T ht
    have := (flow T ht).1
    have endError := pairing_close (μ := η T) (BoundedContinuousFunction.integrable _ _)
      (hf.integrable_of_hasCompactSupport hc) terminal
    rw [abs_sub_comm] at endError
    simp only [Real.norm_eq_abs, sub_zero] at span
    linarith [abs_sub_le (∫ x, f x ∂η T) (∫ x, u.value T x ∂η T) (∫ x, u.value 0 x ∂η 0)]
  have left := estimate hρ
  rw [initial] at left
  have right := estimate hν
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (∫ x, f x ∂ρ T) (∫ x, u.value 0 x ∂ν 0) (∫ x, f x ∂ν T)]

/-- A property of the generator alone, expressed on the finite horizon T. -/
def HasBackwardApproximation (L : (Space d → ℝ) → Space d → ℝ) (T : ℝ) : Prop :=
  ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ ε > (0 : ℝ),
    ∃ u : BackwardTest d T, (∀ x, |u.value T x - f x| ≤ ε) ∧
      ∀ s ∈ Icc 0 T, ∀ x, |u.residual L s x| ≤ ε

/-- Generator-side backward approximations imply equality of the terminal laws. -/
theorem weak_forward_unique_of_backward_approximation (hρ : WeakForward L T ρ)
    (hν : WeakForward L T ν) (initial : ρ 0 = ν 0) (hT : 0 ≤ T)
    (regular : ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Continuous (L f) ∧ HasCompactSupport (L f))
    (approx : HasBackwardApproximation L T) : ρ T = ν T := by
  have := (hρ T ⟨hT, le_rfl⟩).1
  have := (hν T ⟨hT, le_rfl⟩).1
  apply measure_eq_of_compact_tests
  intro f hf hc
  by_contra ne
  let D := |(∫ x, f x ∂ρ T) - ∫ x, f x ∂ν T|
  have pos : 0 < D := abs_pos.mpr (sub_ne_zero.mpr ne)
  have denom : 0 < 2 * (1 + T) := by positivity
  let ε := (D / 2) / (2 * (1 + T))
  obtain ⟨u, terminal, defect⟩ := approx f hf hc ε (div_pos (half_pos pos) denom)
  have bound := weak_forward_comparison hρ hν initial hT u
    (fun s hs => regular _ (u.smooth s hs) (u.compact s hs)) hf.continuous hc terminal defect
  have scale : ε * (2 * (1 + T)) = D / 2 := div_mul_cancel₀ _ denom.ne'
  change D ≤ 2 * ε + 2 * T * ε at bound
  nlinarith

/-- Gibbs identification at a fixed horizon, conditional on constructing backward tests. -/
theorem gibbs_invariant_of_backward_approximation
    (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    {H : Space d → ℝ} (reg : ContDiff ℝ 1 H) {Z : ℝ} (hz : 0 < Z)
    (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x))) (hT : 0 ≤ T)
    (forward : WeakForward (langevinGenerator J R H) T ρ) (initial : ρ 0 = gibbs H Z)
    (approx : HasBackwardApproximation (langevinGenerator J R H) T) : ρ T = gibbs H Z :=
  weak_forward_unique_of_backward_approximation forward
    (gibbs_weak_forward J R skew reg hz mass moment T) initial hT
    (fun _ hf hc => generator_test J R reg hf hc) approx

open scoped Convolution NNReal ContDiff

/-- Spatial convolution with a normalized bump preserves the Lipschitz bound. -/
theorem mollify_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : ContDiffBump (0 : Space d)) {b : Space d → E} {K : ℝ≥0} (lip : LipschitzWith K b) :
    ContDiff ℝ ∞ (φ.normed volume ⋆ b) ∧ LipschitzWith K (φ.normed volume ⋆ b) ∧
      ∀ x, dist ((φ.normed volume ⋆ b) x) (b x) ≤ K * φ.rOut := by
  have smooth : ContDiff ℝ ∞ (φ.normed volume ⋆ b) := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed lip.continuous.locallyIntegrable
  refine ⟨smooth, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · have existsAt := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed (lip.continuous.locallyIntegrable (μ := volume))
    have hi (a : Space d) : Integrable (fun z => φ.normed volume z • b (a-z)) volume :=
      (existsAt a).integrable
    change dist (∫ z, φ.normed volume z • b (x - z)) (∫ z, φ.normed volume z • b (y - z)) ≤ _
    rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
    calc
      _ ≤ ∫ z, φ.normed volume z * (K * dist x y) := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        refine ae_of_all _ fun z => ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
        simpa only [← dist_eq_norm, dist_sub_right] using lip.dist_le_mul (x-z) (y-z)
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · apply φ.dist_normed_convolution_le lip.continuous.aestronglyMeasurable
    intro y hy
    exact (lip.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le K.coe_nonneg)

/-- Smoothing an unbounded Lipschitz drift on scale r preserves its Lipschitz
constant and incurs a uniform error of at most K r. -/
theorem smooth_drift_approximation {b : Space d → Space d} {K : ℝ≥0}
    (lip : LipschitzWith K b) {r : ℝ} (hr : 0 < r) :
    ∃ g : Space d → Space d, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      ∀ x, dist (g x) (b x) ≤ K * r := by
  let φ : ContDiffBump (0 : Space d) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨_, mollify_lipschitz φ lip⟩

end TST.Langevin
