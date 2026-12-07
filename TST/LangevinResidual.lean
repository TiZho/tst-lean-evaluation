module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TST.LangevinSpatial
public import TST.LangevinTransition

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Filter Set Topology
open scoped NNReal Convolution
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fil : Filtration ℝ≥0 m} {b : Space d → Space d} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : Ω → C(ℝ, Space d)) (ad : Adapted fil (fun t ω => z ω (t : ℝ)))

private theorem slope_sandwich {u l v : ℝ → ℝ} {a : ℝ}
    (hl : HasDerivWithinAt l a (Ioi 0) 0) (hv : HasDerivWithinAt v a (Ioi 0) 0)
    (el : l 0 = u 0) (ev : v 0 = u 0) (bounds : ∀ s > 0, l s ≤ u s ∧ u s ≤ v s) :
    HasDerivWithinAt u a (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)] at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hv
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, sub_zero, el]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (bounds s hs).1 _) hs.le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, sub_zero, ev]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (bounds s hs).2 _) hs.le

include ad in
/-- A compact-test generator at time zero also differentiates bounded C² observables.
Only the germ of the observable at the starting point enters the derivative. -/
theorem transition_generator_localize (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    (x : Space d)
    (compact : ∀ g : Space d → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      HasDerivWithinAt (fun s : ℝ => expectedTest P hb z g s.toNNReal x)
        (langevinGenerator J R H g x) (Ioi 0) 0)
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hm : ∀ y, |f y| ≤ M) :
    HasDerivWithinAt (fun s : ℝ => expectedTest P hb z f s.toNNReal x)
      (langevinGenerator J R H f x) (Ioi 0) 0 := by
  let r := ‖x‖ + 1
  have hx : ‖x‖ < r := by dsimp [r]; linarith
  have hr := (norm_nonneg x).trans_lt hx
  let χ : Space d → ℝ := spatialCutoff r hr
  obtain ⟨smooth, supp, props⟩ := spatialCutoff_properties (d := d) hr
  have one : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
    exact (props y).2.1 hy.le
  let g (y : Space d) := χ y * f y
  have germ : g =ᶠ[𝓝 x] f := one.mono fun y hy => by simp [g, hy]
  have dg := compact g (smooth.mul hf) (supp.mul_right)
  rw [generator_germ J R H germ] at dg
  have dc := compact χ smooth supp
  rw [generator_germ J R H one] at dc
  have pc (i : Fin d) : partialD i (fun _ => 1) = fun _ => 0 := funext fun _ => by simp [partialD]
  have zero : langevinGenerator J R H (fun _ => 1) x = 0 := by unfold langevinGenerator; simp only [pc]; simp [partialD]
  rw [zero] at dc
  let Q (v : Space d → ℝ) (s : ℝ) := expectedTest P hb z v s.toNNReal x
  have err : HasDerivWithinAt (fun s => M * (1 - Q χ s)) 0 (Ioi 0) 0 := by
    simpa only [Q, Pi.sub_def, zero_sub, neg_zero, mul_zero] using (((hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (1 : ℝ)).sub dc).const_mul M)
  have eg : Q g 0 = Q f 0 := by simpa [Q, expectedTest_initial] using germ.eq_of_nhds
  have ec : Q χ 0 = 1 := by simpa [Q, expectedTest_initial] using one.eq_of_nhds
  apply slope_sandwich (u := Q f) (l := fun s => Q g s - M*(1-Q χ s)) (v := fun s => Q g s + M*(1-Q χ s))
  · simpa only [Q, sub_zero, Pi.sub_def] using dg.sub err
  · simpa only [Q, add_zero, Pi.add_def] using dg.add err
  · simp [ec, eg]
  · simp [ec, eg]
  · intro s _
    let X (ω : Ω) := drivenPath hb (z ω) x (s.toNNReal : ℝ)
    have mx : Measurable X := (driven_adapted hb z ad x).measurable (i := s.toNNReal)
    have boundχ (y) : |χ y| ≤ 1 := (abs_of_nonneg (props y).1.1).trans_le (props y).1.2
    have int {v : Space d → ℝ} (cv : Continuous v) {N : ℝ} (h : ∀ y, |v y| ≤ N) :
        Integrable (fun ω => v (X ω)) P :=
      Integrable.of_bound (cv.measurable.comp mx).aestronglyMeasurable N (ae_of_all _ fun ω => h _)
    have ic : Integrable (fun ω => χ (X ω)) P := int smooth.continuous boundχ
    have ig : Integrable (fun ω => χ (X ω) * f (X ω)) P := int (smooth.continuous.mul hf.continuous) (fun y =>
      show |χ y * f y| ≤ M by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (boundχ y) (abs_nonneg _)).trans (by simpa using hm y))
    have errBound : |Q f s - Q g s| ≤ M*(1-Q χ s) := by
      change |(∫ ω, f (X ω) ∂P) - ∫ ω, χ (X ω)*f (X ω) ∂P| ≤ M*(1-∫ ω, χ (X ω) ∂P)
      rw [← integral_sub (int hf.continuous hm) ig]
      have h := norm_integral_le_of_norm_le (((integrable_const (1 : ℝ)).sub ic).const_mul M)
        (f := fun ω => f (X ω) - χ (X ω)*f (X ω)) (ae_of_all P fun ω => by
          rw [← one_sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (props _).1.2), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hm _) (sub_nonneg.mpr (props _).1.2))
      simpa only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const (1 : ℝ)) ic,
        integral_const, probReal_univ, one_smul, Real.norm_eq_abs] using h
    obtain ⟨l,u⟩ := abs_le.mp errBound
    change _ ≤ Q f s ∧ Q f s ≤ _
    constructor <;> linarith

attribute [local instance] Measure.Subtype.measureSpace

abbrev bumpBall (φ : ContDiffBump (0 : Space d)) := Metric.closedBall (0 : Space d) φ.rOut

instance bumpBallFiniteVolume (φ : ContDiffBump (0 : Space d)) : IsFiniteMeasure (volume : Measure (bumpBall φ)) :=
  ⟨by rw [Measure.Subtype.volume_univ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]; exact (isCompact_closedBall _ _).measure_lt_top⟩

def bumpAverage (φ : ContDiffBump (0 : Space d)) : C(bumpBall φ, ℝ) →L[ℝ] ℝ :=
  let k : C(bumpBall φ, ℝ) := ⟨fun y => φ.normed volume y, φ.continuous_normed.comp continuous_subtype_val⟩
  (L1.integralCLM (μ := volume)).comp ((ContinuousMap.toLp 1 volume ℝ).comp
    (ContinuousLinearMap.mul ℝ C(bumpBall φ, ℝ) k))

private theorem bumpAverage_apply (φ : ContDiffBump (0 : Space d)) (g : Space d → ℝ)
    (x : Space d) (v : C(bumpBall φ, ℝ)) (e : ∀ y, v y = g (x-y.val)) :
    bumpAverage φ v = (φ.normed volume ⋆ g) x := by
  let k : C(bumpBall φ, ℝ) := ⟨fun y => φ.normed volume y, φ.continuous_normed.comp continuous_subtype_val⟩
  change L1.integralCLM (ContinuousMap.toLp 1 volume ℝ (k*v)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae (ContinuousMap.coeFn_toLp volume (k*v))]
  change (∫ y : bumpBall φ, φ.normed volume y.val * v y) = ∫ y, φ.normed volume y * g (x-y)
  simp_rw [e]
  rw [integral_subtype Metric.isClosed_closedBall.measurableSet (fun y => φ.normed volume y * g (x-y))]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y ∉ Function.support (φ.normed volume) := by
    rw [φ.support_normed_eq]
    exact fun h => hy (Metric.ball_subset_closedBall h)
  simp [Function.notMem_support.mp hn]

def averageSections {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (φ : ContDiffBump (0 : Space d)) : C(D × bumpBall φ, ℝ) →L[ℝ] C(D, ℝ) :=
  let curry : C(D × bumpBall φ, ℝ) →L[ℝ] C(D, C(bumpBall φ, ℝ)) :=
    { toFun := ContinuousMap.curry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := ContinuousMap.continuous_curry }
  (ContinuousLinearMap.compLeftContinuous ℝ D (bumpAverage φ)).comp curry

def shiftedOrigins {D : Type*} [TopologicalSpace D] (a : C(D, Space d))
    (φ : ContDiffBump (0 : Space d)) : C(D × bumpBall φ, Space d) :=
  ⟨fun p => a p.1 - p.2.val, (a.continuous.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)⟩

/-- Spatially mollified transition on a compact family of initial states. -/
def mollifiedCompactTransition {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (a : C(D, Space d)) (φ : ContDiffBump (0 : Space d)) {f : Space d → ℝ}
    (c : Continuous f) (k : HasCompactSupport f) (s : ℝ) : C(D, ℝ) :=
  averageSections φ (compactTransition hb P z ad (shiftedOrigins a φ) c k s)

theorem mollifiedCompactTransition_apply {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (a : C(D, Space d)) (φ : ContDiffBump (0 : Space d)) {f : Space d → ℝ}
    (c : Continuous f) (k : HasCompactSupport f) (s : ℝ) (y : D) :
    mollifiedCompactTransition P hb z ad a φ c k s y =
      (φ.normed volume ⋆ expectedTest P hb z f s.toNNReal) (a y) :=
  bumpAverage_apply φ _ (a y) _ (fun _ => rfl)

theorem mollifiedCompactTransition_derivative {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (a : C(D, Space d)) (φ : ContDiffBump (0 : Space d)) {L : (Space d → ℝ) → Space d → ℝ} {T t : ℝ}
    (fw : ∀ x, WeakForward L T (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (cg : Continuous (L f)) (sg : HasCompactSupport (L f)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (mollifiedCompactTransition P hb z ad a φ hf.continuous hc)
      (mollifiedCompactTransition P hb z ad a φ cg sg t) (Icc 0 T) t :=
  (averageSections φ).hasFDerivAt.comp_hasDerivWithinAt t (compactTransition_derivative hb P z ad
    (shiftedOrigins a φ) (fun y => fw (shiftedOrigins a φ y)) hf hc cg sg ht)

include ad in
/-- At fixed x, compact-uniform differentiation allows the time derivative to pass
through the spatial mollifier, whose support has finite radius. -/
theorem mollifiedTransition_derivative {L : (Space d → ℝ) → Space d → ℝ} {T t : ℝ}
    (fw : ∀ x, WeakForward L T (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (cg : Continuous (L f)) (sg : HasCompactSupport (L f)) (ht : t ∈ Icc 0 T)
    (φ : ContDiffBump (0 : Space d)) (x : Space d) :
    HasDerivWithinAt (fun s : ℝ => (φ.normed volume ⋆ expectedTest P hb z f s.toNNReal) x)
      ((φ.normed volume ⋆ expectedTest P hb z (L f) t.toNNReal) x) (Icc 0 T) t := by
  let a := ContinuousMap.const Unit x
  have der := mollifiedCompactTransition_derivative P hb z ad a φ fw hf hc cg sg ht
  have scalar := (ContinuousMap.evalCLM ℝ ()).hasFDerivAt.comp_hasDerivWithinAt t der
  change HasDerivWithinAt (fun s => mollifiedCompactTransition P hb z ad a φ hf.continuous hc s ())
    (mollifiedCompactTransition P hb z ad a φ cg sg t ()) _ _ at scalar
  simpa only [mollifiedCompactTransition_apply, a, ContinuousMap.const_apply] using scalar

private theorem derivative_gap {u v : ℝ → ℝ} {a b C k : ℝ}
    (hu : HasDerivWithinAt u a (Ioi 0) 0) (hv : HasDerivWithinAt v b (Ioi 0) 0)
    (start : u 0 = v 0) (gap : ∀ s > 0, |u s - v s| ≤ C * Real.exp (k*s) * s) :
    |a-b| ≤ C := by
  have der := hu.sub hv
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp der
  have rhs : Continuous (fun s : ℝ => C * Real.exp (k*s)) := by fun_prop
  have endpt := (rhs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mul_zero, Real.exp_zero, mul_one] at endpt
  apply le_of_tendsto_of_tendsto lim.abs endpt
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [slope_def_field, Pi.sub_apply, start, sub_self, sub_zero, abs_div, abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr (gap s hs)

include ad in
/-- Right generator at a point for bounded C² tests, deduced from the weak
equation for compact tests. No global derivative bounds on the test are required. -/
theorem bounded_generator_of_weak_forward (J R : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} (reg : ContDiff ℝ 1 H) (x : Space d)
    (fw : WeakForward (langevinGenerator J R H) 1 (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hm : ∀ y, |f y| ≤ M) :
    HasDerivWithinAt (fun s : ℝ => expectedTest P hb z f s.toNNReal x)
      (langevinGenerator J R H f x) (Ioi 0) 0 := by
  apply transition_generator_localize P hb z ad J R H x _ hf hm
  intro g cg sg
  obtain ⟨cl, sl⟩ := generator_test J R reg cg sg
  have der := compactTransition_derivative hb P z ad (ContinuousMap.const Unit x) (fun _ => fw)
    cg sg cl sl (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have small := ((ContinuousMap.evalCLM ℝ ()).hasFDerivAt.comp_hasDerivWithinAt 0 der).mono_of_mem_nhdsWithin
    (s := Ioi 0) (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  change HasDerivWithinAt (fun s : ℝ => expectedTest P hb z g s.toNNReal x) (expectedTest P hb z (langevinGenerator J R H g) (0 : ℝ).toNNReal x) _ _ at small
  simpa only [Real.toNNReal_zero, expectedTest_initial] using small

include ad in
/-- At duration q the mollified backward equation has an O(radius) residual,
provided the transitions compose on the terminal test. -/
theorem mollifiedTransition_residual (J R : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} (reg : ContDiff ℝ 1 H)
    (fw : ∀ T x, WeakForward (langevinGenerator J R H) T (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {A : ℝ≥0} (lip : LipschitzWith A f) (q : ℝ≥0)
    (compose : ∀ h : ℝ≥0, expectedTest P hb z f (q+h) =
      expectedTest P hb z (expectedTest P hb z f q) h)
    (φ : ContDiffBump (0 : Space d)) (x : Space d) :
    let L := langevinGenerator J R H
    |(φ.normed volume ⋆ expectedTest P hb z (L f) q) x -
      L (φ.normed volume ⋆ expectedTest P hb z f q) x| ≤
      (A * Real.exp (K*(q : ℝ))) * (K*φ.rOut) := by
  intro L
  let g := expectedTest P hb z f q
  obtain ⟨M, bound⟩ := hc.exists_bound_of_continuous hf.continuous
  let B := A * Real.toNNReal (Real.exp (K*(q : ℝ)))
  have lg : LipschitzWith B g := expectedTest_lipschitz P hb z ad lip bound q
  obtain ⟨cg, _, close⟩ := mollify_lipschitz φ lg
  have mg (y) : |(φ.normed volume ⋆ g) y| ≤ B*φ.rOut + M := by
    simpa only [dist_zero_right, Real.norm_eq_abs] using
      (dist_triangle ((φ.normed volume ⋆ g) y) (g y) 0).trans
        (add_le_add (close y) (show dist (g y) 0 ≤ M by simpa [g] using expectedTest_bound P hb z bound q y))
  have second := bounded_generator_of_weak_forward P hb z ad J R reg x (fw 1 x) (cg.of_le (by norm_num)) mg
  obtain ⟨cl,sl⟩ := generator_test J R reg hf hc
  have dur : (q : ℝ) ∈ Icc 0 (q+1 : ℝ) := ⟨q.coe_nonneg, by linarith⟩
  have first := mollifiedTransition_derivative P hb z ad (fw _) hf hc cl sl dur φ x
  have shift : HasDerivWithinAt (fun h : ℝ => (q : ℝ)+h) 1 (Icc 0 1) 0 := by
    simpa [Function.comp_def] using ((hasDerivAt_id' (0 : ℝ)).const_add (q : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  have maps : MapsTo (fun h : ℝ => (q : ℝ)+h) (Icc 0 1) (Icc 0 (q+1 : ℝ)) :=
    fun h hh => ⟨add_nonneg q.coe_nonneg hh.1, add_le_add_right hh.2 _⟩
  have shifted := first.scomp_of_eq 0 shift maps (add_zero _).symm
  have right := shifted.mono_of_mem_nhdsWithin (s := Ioi 0)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  simp only [Function.comp_def, one_smul, Real.toNNReal_coe] at right
  have est := derivative_gap (C := (B : ℝ)*(K*φ.rOut)) (k := (K : ℝ)) right second (by simp [g, expectedTest_initial]) (by
    intro h hh
    have dur' : ((q : ℝ)+h).toNNReal = q + h.toNNReal := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_add q.coe_nonneg hh.le
    rw [dur', compose]
    have step := expectedTest_mollify_error P hb z ad lg (expectedTest_bound P hb z bound q) φ x h.toNNReal
    rw [Real.coe_toNNReal h hh.le] at step
    exact step.trans_eq (by ring))
  simpa only [B, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le] using est

include ad in
/-- One spatial radius controls both the compact terminal test error and the
backward residual, uniformly in the initial point and over the given horizon. -/
theorem mollifiedTransition_approximation (J R : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} (reg : ContDiff ℝ 1 H)
    (fw : ∀ T x, WeakForward (langevinGenerator J R H) T (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (T : ℝ≥0) (compose : ∀ q ≤ T, ∀ h : ℝ≥0, expectedTest P hb z f (q+h) =
      expectedTest P hb z (expectedTest P hb z f q) h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ContDiffBump (0 : Space d), HasCompactSupport (φ.normed volume ⋆ f) ∧
      (∀ x, dist ((φ.normed volume ⋆ f) x) (f x) ≤ ε) ∧
      ∀ q ≤ T, ∀ x, let L := langevinGenerator J R H
        |(φ.normed volume ⋆ expectedTest P hb z (L f) q) x -
          L (φ.normed volume ⋆ expectedTest P hb z f q) x| ≤ ε := by
  obtain ⟨A, lip⟩ := compact_terminal_lipschitz hf hc
  let C := (A : ℝ) * Real.exp (K*(T : ℝ)) * K
  have pos : 0 < 1 + A + C := by dsimp [C]; positivity
  let r := ε / (1 + A + C)
  have hr : 0 < r := div_pos hε pos
  let φ : ContDiffBump (0 : Space d) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have budget : (1 + A + C)*r = ε := by dsimp [r]; field_simp
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have ha := (mul_le_mul_of_nonneg_right (show (A : ℝ) ≤ 1+A+C by linarith) hr.le).trans_eq budget
  have hC := (mul_le_mul_of_nonneg_right (show C ≤ 1+A+C by linarith [A.coe_nonneg]) hr.le).trans_eq budget
  refine ⟨φ, φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc, fun x => ((mollify_lipschitz φ lip).2.2 x).trans ha, ?_⟩
  intro q hq x L
  apply (mollifiedTransition_residual P hb z ad J R reg fw hf hc lip q (compose q hq) φ x).trans
  change _ ≤ ε
  rw [← mul_assoc]
  apply le_trans _ hC
  dsimp only [C, φ]
  gcongr

end TST.Langevin
