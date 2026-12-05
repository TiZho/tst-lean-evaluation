module

public import TST.LangevinPath
public import TST.GibbsStationary
public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

variable {d : ℕ} {b : Space d → Space d} {K : ℝ≥0}

/-- Estimate the drift integral in terms of the driving path, without taking a
maximum over sample paths. The additive input includes the initial state. -/
theorem drift_energy (lip : LipschitzWith K b) {X u : ℝ → Space d}
    (cx : Continuous X) (cu : Continuous u) {t : ℝ} (ht : 0 ≤ t)
    (eq : ∀ s ∈ Icc 0 t, X s = (∫ r in 0..s, b (X r)) + u s) :
    ‖∫ r in 0..t, b (X r)‖^2 ≤
      Real.exp ((2 * K + 1) * t) * ∫ r in 0..t, ‖b (u r)‖^2 := by
  let c : ℝ := 2 * K + 1
  let F (s : ℝ) := ∫ r in 0..s, b (X r)
  have df (s) : HasDerivAt F (b (X s)) s :=
    ((lip.continuous.comp cx).integral_hasStrictDerivAt 0 s).hasDerivAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun s => (df s).continuousAt
  let g (s : ℝ) := Real.exp (-c * s) * ‖F s‖^2
  let rate (s : ℝ) := Real.exp (-c * s) * (2 * ⟪F s, b (X s)⟫ - c * ‖F s‖^2)
  have dg (s) : HasDerivAt g (rate s) s := by
    convert! (((hasDerivAt_id s).const_mul (-c)).exp.mul (df s).norm_sq) using 1
    dsimp [rate]
    ring
  have cr : Continuous rate :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (cf.inner (lip.continuous.comp cx))).sub
        (continuous_const.mul (cf.norm.pow 2)))
  have cmp (s) (hs : s ∈ Icc 0 t) : rate s ≤ ‖b (u s)‖^2 := by
    have grow := (dist_triangle (b (X s)) (b (u s)) 0).trans
      (add_le_add_left (lip.dist_le_mul (X s) (u s)) _)
    have delta : dist (X s) (u s) = ‖F s‖ := by rw [eq s hs, dist_add_self_left]
    rw [delta] at grow
    simp only [dist_zero_right] at grow
    have inn := real_inner_le_norm (F s) (b (X s))
    have mult := mul_le_mul_of_nonneg_left grow (norm_nonneg (F s))
    have energy : 2 * ⟪F s, b (X s)⟫ - c * ‖F s‖^2 ≤ ‖b (u s)‖^2 := by
      dsimp [c]
      change ‖F s‖ * ‖b (X s)‖ ≤ ‖F s‖ * (K * ‖F s‖ + ‖b (u s)‖) at mult
      nlinarith [sq_nonneg (‖F s‖ - ‖b (u s)‖)]
    have hc : 0 ≤ c := by dsimp [c]; positivity
    exact (mul_le_mul_of_nonneg_left energy (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hs.1)))
  have le := intervalIntegral.integral_mono_on (μ := volume) ht (cr.intervalIntegrable _ _)
    (((lip.continuous.comp cu).norm.pow 2).intervalIntegrable _ _) cmp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dg s) (cr.intervalIntegrable _ _)] at le
  have scaled := mul_le_mul_of_nonneg_left le (Real.exp_pos (c*t)).le
  have cancel : Real.exp (c*t) * Real.exp (-c*t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  simpa only [g, F, mul_zero, Real.exp_zero, intervalIntegral.integral_same, norm_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, ← mul_assoc, cancel, one_mul, Pi.pow_apply, Function.comp_apply] using scaled

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem drift_memLp {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (lip : LipschitzWith K b) {u : A → Space d} (hu : MemLp u 2 μ) :
    MemLp (fun a => b (u a)) 2 μ := by
  have centered : LipschitzWith K (fun x => b x - b 0) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using lip.dist_le_mul x y
  have hc := centered.comp_memLp (by simp) hu
  simpa [Function.comp_def, Pi.add_def] using hc.add (memLp_const (b 0))

/-- Propagation of the second moment from a time-space L² additive input. -/
theorem path_second_moment (lip : LipschitzWith K b) {X u : ℝ → Ω → Space d}
    {t : ℝ} (ht : 0 ≤ t) (cx : ∀ ω, Continuous (fun s => X s ω))
    (cu : ∀ ω, Continuous (fun s => u s ω)) (xm : Measurable (X t))
    (hu : MemLp (Function.uncurry u) 2 ((volume.restrict (Ioc 0 t)).prod P))
    (ut : MemLp (u t) 2 P)
    (eq : ∀ ω s, s ∈ Icc 0 t → X s ω = (∫ r in 0..s, b (X r ω)) + u s ω) :
    Integrable (fun ω => ‖X t ω‖^2) P := by
  have hd := drift_memLp lip hu
  have hi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have ir : Integrable (fun ω => ∫ s in 0..t, ‖b (u s ω)‖^2) P := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hi.integral_prod_right
  have it := (memLp_two_iff_integrable_sq_norm ut.aestronglyMeasurable).mp ut
  let M := Real.exp ((2 * K + 1) * t)
  apply ((ir.const_mul (2*M)).add (it.const_mul 2)).mono' (xm.norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  have e := drift_energy lip (cx ω) (cu ω) ht (eq ω)
  let v := ∫ r in 0..t, b (X r ω)
  have tri : ‖X t ω‖ ≤ ‖v‖ + ‖u t ω‖ := (eq ω t ⟨ht,le_rfl⟩) ▸ norm_add_le _ _
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  change ‖‖X t ω‖^2‖ ≤ (2*M) * _ + 2 * _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖v‖^2 ≤ M * _ at e
  nlinarith [sq_nonneg (‖v‖ - ‖u t ω‖)]

/-- Coordinate Brownian second moments suffice, with no independence assumption
between the coordinates needed for this estimate. -/
theorem brownian_driver_L2 (W : ℝ≥0 → Ω → Space d)
    (bm : ∀ i : Fin d, IsPreBrownianReal (fun s ω => W s ω i) P)
    (wm : ∀ s, Measurable (W s)) (cw : ∀ ω, Continuous (fun s => W s ω)) :
    (∀ s, MemLp (W s) 2 P) ∧ ∀ t : ℝ, MemLp (fun z : ℝ × Ω => W z.1.toNNReal z.2)
      2 ((volume.restrict (Ioc 0 t)).prod P) := by
  have ci (i : Fin d) (s : ℝ≥0) : Integrable (fun ω => (W s ω i)^2) P :=
    ((bm i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable_sq
  have em (i : Fin d) (s : ℝ≥0) : Measurable (fun ω => W s ω i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp (wm s)
  have joint : Measurable (fun z : ℝ × Ω => W z.1.toNNReal z.2) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (cw ω).comp continuous_real_toNNReal)
      (fun s => wm s.toNNReal)
  constructor
  · intro s
    apply (memLp_two_iff_integrable_sq_norm (wm s).aestronglyMeasurable).mpr
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => ci i s
  intro t
  apply (memLp_two_iff_integrable_sq_norm joint.aestronglyMeasurable).mpr
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  apply integrable_finsetSum
  intro i _
  apply (integrable_prod_iff (((PiLp.continuous_apply 2 _ i).measurable.comp joint).pow_const 2).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun s => ci i s.toNNReal), ?_⟩
  have mean (s : ℝ) : (∫ ω, ‖(W s.toNNReal ω i)^2‖ ∂P) = (s.toNNReal : ℝ) := by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [← variance_of_integral_eq_zero (em i s.toNNReal).aemeasurable
      ((bm i).integral_eval s.toNNReal), ((bm i).hasLaw_eval s.toNNReal).variance_eq,
      variance_id_gaussianReal]
  change Integrable (fun s : ℝ => ∫ ω, ‖(W s.toNNReal ω i)^2‖ ∂P) (volume.restrict (Ioc 0 t))
  simp_rw [mean]
  exact ((NNReal.continuous_coe.comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Joint measurability and finite second moments for the very same continuous
adapted Langevin path as in the pathwise construction. Only evaluations at
nonnegative times enter: real test times are clamped to zero on the left. -/
theorem langevin_process_bounds (fil : Filtration ℝ≥0 m) (J R σ : Space d →L[ℝ] Space d)
    {grad : Space d → Space d} (lip : LipschitzWith K grad)
    (ξ : Ω → Space d) (initial : MemLp ξ 2 P)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (bm : ∀ i : Fin d, IsPreBrownianReal (fun s ω => W s ω i) P)
    (X : Ω → C(ℝ, Space d)) (adapted : Adapted fil (fun t ω => X ω (t : ℝ)))
    (eq : ∀ ω (t : ℝ≥0), X ω t =
      (ξ ω + ∫ s in 0..(t : ℝ), (J - R) (grad (X ω s))) + σ (W t ω)) :
    Measurable (fun z : ℝ × Ω => X z.2 (z.1.toNNReal : ℝ)) ∧
      ∀ t : ℝ≥0, Integrable (fun ω => ‖X ω (t : ℝ)‖^2) P := by
  have noise := brownian_driver_L2 W bm (fun _ => ad.measurable) cw
  refine ⟨measurable_uncurry_of_continuous_of_measurable
    (fun ω => (X ω).continuous.comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
    (fun s => adapted.measurable (i := s.toNNReal)), ?_⟩
  intro t
  let u (s : ℝ) (ω : Ω) := ξ ω + σ (W s.toNNReal ω)
  have cu (ω) : Continuous (fun s => u s ω) :=
    continuous_const.add (σ.continuous.comp ((cw ω).comp continuous_real_toNNReal))
  have hu : MemLp (Function.uncurry u) 2 ((volume.restrict (Ioc 0 (t : ℝ))).prod P) :=
    (initial.comp_snd _).add (σ.comp_memLp' (noise.2 t))
  have ut : MemLp (u t) 2 P := by
    simpa [u, Function.comp_def, Pi.add_def] using initial.add (σ.comp_memLp' (noise.1 t))
  apply path_second_moment (drift_lipschitz J R lip) t.coe_nonneg
    (fun ω => (X ω).continuous) cu (adapted.measurable (i := t)) hu ut
  intro ω s hs
  have e := eq ω s.toNNReal
  rw [Real.coe_toNNReal s hs.1] at e
  rw [e]
  dsimp [u]
  abel

/-- Starting in the Gibbs law supplies the initial L² hypothesis in the
process estimate. The same solution has all the marginal moment and joint
measurability properties required by the weak forward theorem. -/
theorem exists_gibbs_started_langevin (fil : Filtration ℝ≥0 m) (J R σ : Space d →L[ℝ] Space d)
    {H : Space d → ℝ} (reg : Continuous H) (lip : LipschitzWith K (gradient H))
    {Z : ℝ} (hz : 0 < Z) (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (law : P.map ξ = gibbs H Z)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0) (bm : ∀ i : Fin d, IsPreBrownianReal (fun s ω => W s ω i) P) :
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧
      (∀ ω, X ω 0 = ξ ω) ∧ (∀ ω (t : ℝ≥0), X ω t =
        (ξ ω + ∫ s in 0..(t : ℝ), (J - R) (gradient H (X ω s))) + σ (W t ω)) ∧
      Measurable (fun z : ℝ × Ω => X z.2 (z.1.toNNReal : ℝ)) ∧
      ∀ t : ℝ≥0, Integrable (fun ω => ‖X ω (t : ℝ)‖^2) P := by
  obtain ⟨X, ax, atZero, eq⟩ := exists_adapted_langevin fil J R σ lip ξ init W ad cw w₀
  have mx := init.mono (fil.le 0) le_rfl
  have start : Integrable (fun x => ‖x‖^2) (P.map ξ) := law ▸ gibbs_second_moment reg hz moment
  have l2 : MemLp ξ 2 P := (memLp_two_iff_integrable_sq_norm mx.aestronglyMeasurable).mpr
    ((integrable_map_measure (by fun_prop) mx.aemeasurable).mp start)
  exact ⟨X, ax, atZero, eq, langevin_process_bounds fil J R σ lip ξ l2 W ad cw bm X ax eq⟩

end TST.Langevin
