/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
Modified for TST. Adaptation of ContAdaptedDensity and CommonCovariationL2
to arbitrary common filtrations and predictable L² kernels. See LICENSE-MathFin.
-/
module

public import TSTFinite
public import MathFin.Probability.Brownian.Ito.Filtered.ContAdaptedDensity

@[expose] public section
noncomputable section
namespace TST.Predictable
open MeasureTheory ProbabilityTheory Filter Topology MathFin.FilteredIto
open CommonIto CommonNoise CommonPredictable CommonIntegral CommonContinuous CommonCovariation
open MathFin (unifPart)
open scoped NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

abbrev Kernel (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) :=
  Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)

structure ContinuousKernel (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) where
  process : ℝ≥0 → Ω → ℝ
  bound : ℝ
  good : GoodProcess ℱ μ T process bound

def ContinuousKernel.kernel (g : ContinuousKernel ℱ μ T) : Kernel ℱ μ T :=
  (MemLp.of_bound g.good.pred.aestronglyMeasurable g.bound
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact g.good.bdd _ _)).toLp _

theorem ContinuousKernel.rep (g : ContinuousKernel ℱ μ T) :
    ⇑g.kernel =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => g.process p.1 p.2 :=
  MemLp.coeFn_toLp _

/-- The ramp smoothing of a simple process. -/
private def rampStep (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ p ∈ V.value.support, rampFn p.1 p.2 n t * V.value p ω

private theorem rampStep_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) (n : ℕ) (t : ℝ≥0) :
    StronglyMeasurable[(ℱ t : MeasurableSpace Ω)] (rampStep ℱ V n t) := by
  have hterm : ∀ p ∈ V.value.support,
      StronglyMeasurable[(ℱ t : MeasurableSpace Ω)]
        (fun ω => rampFn p.1 p.2 n t * V.value p ω) := by
    intro p hp
    by_cases htp : t ≤ p.1
    · have h0 : (fun ω => rampFn p.1 p.2 n t * V.value p ω) = fun _ => 0 := by
        funext ω; rw [rampFn_of_le (V.le_of_mem_support_value p hp) n htp, zero_mul]
      rw [h0]; exact stronglyMeasurable_const
    · have hle : (ℱ p.1 : MeasurableSpace Ω) ≤ ℱ t :=
        ℱ.mono (not_le.mp htp).le
      have hm : Measurable[(ℱ t : MeasurableSpace Ω)] (V.value p) :=
        (V.measurable_value p).mono hle le_rfl
      exact (hm.const_mul _).stronglyMeasurable
  have := Finset.stronglyMeasurable_sum (f := fun p ω => rampFn p.1 p.2 n t * V.value p ω)
    V.value.support hterm
  convert this using 1
  funext ω
  simp [rampStep, Finset.sum_apply]

private theorem rampStep_cont (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) (n : ℕ) (ω : Ω) :
    Continuous fun t => rampStep ℱ V n t ω := by
  unfold rampStep
  exact continuous_finsetSum _ fun p _ => (continuous_rampFn p.1 p.2 n).mul continuous_const

private theorem rampStep_bdd (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |rampStep ℱ V n t ω| ≤ (V.value.support.card : ℝ) * V.valueBound := by
  unfold rampStep
  calc |∑ p ∈ V.value.support, rampFn p.1 p.2 n t * V.value p ω|
      ≤ ∑ p ∈ V.value.support, |rampFn p.1 p.2 n t * V.value p ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ V.value.support, V.valueBound := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        have h1 := abs_rampFn_le_one p.1 p.2 n t
        have h2 : |V.value p ω| ≤ V.valueBound := by
          simpa [Real.norm_eq_abs] using V.value_le_valueBound p ω
        calc |rampFn p.1 p.2 n t| * |V.value p ω| ≤ 1 * V.valueBound :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = V.valueBound := one_mul _
    _ = (V.value.support.card : ℝ) * V.valueBound := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pointwise convergence of the ramp smoothing off time zero. -/
private theorem tendsto_rampStep (ℱ : Filtration ℝ≥0 mΩ)
    (V : SimpleProcess ℝ ℱ) {t : ℝ≥0} (ht : t ≠ 0) (ω : Ω) :
    Tendsto (fun n => rampStep ℱ V n t ω) atTop (𝓝 (⇑V t ω)) := by
  have hV : ⇑V t ω = ∑ p ∈ V.value.support,
      (Set.Ioc p.1 p.2).indicator (fun _ => (1 : ℝ)) t * V.value p ω := by
    rw [SimpleProcess.apply_eq, Set.indicator_of_notMem (by simpa using ht), zero_add,
      Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : t ∈ Set.Ioc p.1 p.2
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [hV]
  apply tendsto_finsetSum
  intro p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_rampFn_eq_indicator (V.le_of_mem_support_value p hp) t] with n hn
  rw [hn]

private def approx (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ≥0)
    (V : SimpleProcess ℝ ℱ) (n : ℕ) : ContinuousKernel ℱ μ T where
  process := rampStep ℱ V n
  bound := V.value.support.card * V.valueBound
  good := {
    adapted := fun t => (rampStep_adapted ℱ V n t).measurable
    pred := (StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (rampStep_adapted ℱ V n) (fun ω _ => (rampStep_cont ℱ V n ω).continuousWithinAt)).measurable
    bdd := rampStep_bdd ℱ V n
    cont := ae_of_all _ fun ω => (rampStep_cont ℱ V n ω).continuousOn
    nonneg := by
      have := V.valueBound_nonneg
      positivity }

private theorem rampStep_limit (V : TBoundedSP T ℱ) :
    Tendsto (fun n => (approx μ T V.val n).kernel) atTop
      (𝓝 (simpleAssemblyT (μ := μ) T ℱ V)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  set bnd : ℝ := (V.val.value.support.card : ℝ) * V.val.valueBound
  have hcoeV : ⇑(simpleAssemblyT (μ := μ) T ℱ V)
      =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry ⇑V.val :=
    (memLp_uncurry_trim_T T ℱ V.val).coeFn_toLp
  have key := MathFin.tendsto_eLpNorm_sub_of_dominated_convergence
    (p := 2) (ν := trimMeasureT (μ := μ) T ℱ) (by norm_num)
    (F := fun n => ⇑((approx μ T V.val n).kernel))
    (f := ⇑(simpleAssemblyT (μ := μ) T ℱ V)) (fun _ => bnd)
    (fun n => (Lp.aestronglyMeasurable _)) (memLp_const bnd)
    (fun n => by
      filter_upwards [(approx μ T V.val n).rep] with z hz
      rw [hz, Real.norm_eq_abs]
      exact rampStep_bdd ℱ V.val n z.1 z.2)
    (by
      filter_upwards [hcoeV, ae_fst_mem_Ioc_trimMeasure_T (μ := μ) T ℱ,
        ae_all_iff.mpr fun n => (approx μ T V.val n).rep]
        with z hzV hz1 hzn
      rw [hzV]
      simp only [hzn]
      exact tendsto_rampStep ℱ V.val (ne_of_gt hz1.1) z.2)
  exact key

/-- Density on the shared filtration, even when it is larger than that of any driver. -/
theorem density (φ : Kernel ℱ μ T) :
    ∃ g : ℕ → ContinuousKernel ℱ μ T, Tendsto (fun n => (g n).kernel) atTop (𝓝 φ) := by
  have near (ε : ℝ) (pos : 0 < ε) : ∃ g : ContinuousKernel ℱ μ T, dist g.kernel φ < ε := by
    obtain ⟨V, hv⟩ := (simpleAssembly_T_denseRange (μ := μ) T ℱ).exists_dist_lt φ (half_pos pos)
    obtain ⟨n, hn⟩ := ((rampStep_limit (μ := μ) V).eventually
      (Metric.ball_mem_nhds _ (half_pos pos))).exists
    rw [dist_comm] at hv
    exact ⟨approx μ T V.val n, (dist_triangle _ _ _).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hn) hv).trans_eq (add_halves ε))⟩
  choose g hg using fun n : ℕ => near _ (Nat.one_div_pos_of_nat (n := n))
  exact ⟨g, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hg n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

variable {w : ℝ≥0 → Ω → ℝ} {C : ℝ}

def weighted (w : ℝ≥0 → Ω → ℝ) (x y : Kernel ℱ μ T) (p : ℝ≥0 × Ω) :=
  w p.1 p.2 * x p * y p

omit [IsProbabilityMeasure μ] in
private theorem weighted_int (hw : GoodProcess ℱ μ T w C) (x y : Kernel ℱ μ T) :
    Integrable (weighted w x y) (trimMeasureT (μ := μ) T ℱ) := by
  have prod := (Lp.memLp x).integrable_mul (Lp.memLp y)
  exact (prod.bdd_mul (c := C) hw.pred.aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hw.bdd _ _)).congr
    (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)

omit [IsProbabilityMeasure μ] in
private theorem weighted_bound (hw : GoodProcess ℱ μ T w C) (x y : Kernel ℱ μ T) :
    ∫ p, |weighted w x y p| ∂(trimMeasureT (μ := μ) T ℱ) ≤ C * (‖x‖ * ‖y‖) := by
  have cs := MathFin.integral_abs_mul_le_sqrt_mul_sqrt (Lp.memLp x) (Lp.memLp y)
  rw [← MathFin.lp_two_norm_sq, ← MathFin.lp_two_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at cs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cs hw.nonneg)
  rw [← integral_const_mul]
  apply integral_mono (weighted_int hw x y).abs
    (((Lp.memLp x).integrable_mul (Lp.memLp y)).abs.const_mul C)
  intro p
  dsimp only
  rw [weighted, mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw.bdd _ _) (abs_nonneg _)

/-- Continuity of the time bracket in both predictable L² arguments. -/
theorem bracket_bound (hw : GoodProcess ℱ μ T w C) (x y u v : Kernel ℱ μ T) :
    (∫ ω, |(∫ s, weighted w u v (s,ω) ∂timeMeasureT T) -
      ∫ s, weighted w x y (s,ω) ∂timeMeasureT T| ∂μ) ≤
        C * (‖x-u‖ * ‖y‖ + ‖u‖ * ‖y-v‖) := by
  let F := weighted w x y
  let G := weighted w u v
  let ν := trimMeasureT (μ := μ) T ℱ
  have diff : Integrable (fun p => F p - G p) ν := (weighted_int hw x y).sub (weighted_int hw u v)
  have f := integrable_of_integrable_trim ℱ.predictable_le_prod (weighted_int hw x y)
  have g := integrable_of_integrable_trim ℱ.predictable_le_prod (weighted_int hw u v)
  have L := integrable_of_integrable_trim ℱ.predictable_le_prod diff.abs
  apply le_trans (b := ∫ p, |F p - G p| ∂((timeMeasureT T).prod μ))
  · rw [integral_prod_symm _ L]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) L.integral_prod_right
    filter_upwards [f.prod_left_ae, g.prod_left_ae] with ω hf hg
    rw [abs_sub_comm, ← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  · rw [integral_trim_ae ℱ.predictable_le_prod diff.abs.aestronglyMeasurable, mul_add]
    refine le_trans ?_ (add_le_add (weighted_bound hw (x-u) y) (weighted_bound hw u (y-v)))
    rw [← integral_add (weighted_int hw (x-u) y).abs (weighted_int hw u (y-v)).abs]
    apply integral_mono_ae diff.abs
      ((weighted_int hw (x-u) y).abs.add (weighted_int hw u (y-v)).abs)
    filter_upwards [Lp.coeFn_sub x u, Lp.coeFn_sub y v] with p hx hy
    have eq : F p - G p = weighted w (x-u) y p + weighted w u (y-v) p := by
      simp only [F, G, weighted, hx, hy, Pi.sub_apply]
      ring
    rw [eq]
    exact abs_add_le _ _

variable {W : ℝ≥0 → Ω → ℝ}

private theorem rep_weight {x y : Kernel ℱ μ T} {a b : ℝ≥0 → Ω → ℝ}
    (hx : ⇑x =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => a p.1 p.2)
    (hy : ⇑y =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => b p.1 p.2) :
    ∀ᵐ ω ∂μ, (∫ s, weighted w x y (s,ω) ∂timeMeasureT T) =
      ∫ s, w s ω * a s ω * b s ω ∂timeMeasureT T := by
  have eq : weighted w x y =ᵐ[(timeMeasureT T).prod μ] fun p => w p.1 p.2 * a p.1 p.2 * b p.1 p.2 := by
    apply ae_of_ae_trim ℱ.predictable_le_prod
    filter_upwards [hx, hy] with p ex ey
    rw [weighted, ex, ey]
  have swap : ∀ᵐ p ∂μ.prod (timeMeasureT T), weighted w x y (p.2,p.1) =
      w p.2 p.1 * a p.2 p.1 * b p.2 p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae eq
  filter_upwards [Measure.ae_ae_of_ae_prod swap] with ω he
  exact integral_congr_ae he

/-- The diagonal covariation limit for predictable, possibly discontinuous amplitudes. -/
theorem same_driver (law : IsFilteredPreBrownian W ℱ μ)
    (wc : ∀ ω, Continuous fun t => W t ω) (hw : GoodProcess ℱ μ T w C)
    {x y : Kernel ℱ μ T} {a b : ℝ≥0 → Ω → ℝ}
    (hx : ⇑x =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => a p.1 p.2)
    (hy : ⇑y =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => b p.1 p.2) :
    Tendsto (fun n => ∫ ω, |∑ j ∈ Finset.range n, w (unifPart T n j) ω *
      gridIncr T n j (fun t => itoContinuousMod T law.measurable_eval x t ω) *
      gridIncr T n j (fun t => itoContinuousMod T law.measurable_eval y t ω) -
      ∫ s, w s ω * a s ω * b s ω ∂timeMeasureT T| ∂μ) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := density x
  obtain ⟨v, hv⟩ := density y
  have meas := fun t => (hw.adapted t).mono (ℱ.le t) le_rfl
  have approxInt := fun k => integrable_timeIntegral_mul T hw (u k).rep (v k).rep
  refine tendsto_of_approx
    (S' := fun k n ω => ∑ j ∈ Finset.range n, w (unifPart T n j) ω *
      gridIncr T n j (fun t => itoContinuousMod T law.measurable_eval (u k).kernel t ω) *
      gridIncr T n j (fun t => itoContinuousMod T law.measurable_eval (v k).kernel t ω))
    (L' := fun k ω => ∫ s, w s ω * (u k).process s ω * (v k).process s ω ∂timeMeasureT T)
    (fun n => integrable_frozenBilinear law wc law wc T n meas hw.bdd x y)
    (fun k n => integrable_frozenBilinear law wc law wc T n meas hw.bdd _ _)
    approxInt (fun k => (approxInt k).sub (integrable_timeIntegral_mul T hw hx hy))
    (fun k n => integral_abs_frozenBilinear_sub_le law wc law wc T n hw.nonneg meas hw.bdd _ _ _ _)
    (tendsto_approxError C hu hv) ?_
    (fun k => tendsto_covariation_same law wc T hw (u k).good (v k).good (u k).rep (v k).rep)
  refine squeeze_zero (fun k => integral_nonneg fun ω => abs_nonneg _) (fun k => ?_)
    (tendsto_approxError C hu hv)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (bracket_bound hw x y (u k).kernel (v k).kernel)
  filter_upwards [rep_weight (w := w) hx hy, rep_weight (w := w) (u k).rep (v k).rep]
    with ω h₁ h₂
  rw [h₁, h₂]

/-- Distinct independent drivers still have zero weighted covariation. -/
theorem cross_driver {Z : ℝ≥0 → Ω → ℝ} (pair : IndependentPair ℱ W Z μ)
    (wc : ∀ ω, Continuous fun t => W t ω) (zc : ∀ ω, Continuous fun t => Z t ω)
    (hw : GoodProcess ℱ μ T w C) (x y : Kernel ℱ μ T) :
    Tendsto (fun n => ∫ ω, |∑ j ∈ Finset.range n, w (unifPart T n j) ω *
      gridIncr T n j (fun t => itoContinuousMod T pair.left.measurable_eval x t ω) *
      gridIncr T n j (fun t => itoContinuousMod T pair.right.measurable_eval y t ω)| ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := density x
  obtain ⟨v, hv⟩ := density y
  have meas := fun t => (hw.adapted t).mono (ℱ.le t) le_rfl
  have key := tendsto_of_approx (ν := μ)
    (S' := fun k n ω => ∑ j ∈ Finset.range n, w (unifPart T n j) ω *
      gridIncr T n j (fun t => itoContinuousMod T pair.left.measurable_eval (u k).kernel t ω) *
      gridIncr T n j (fun t => itoContinuousMod T pair.right.measurable_eval (v k).kernel t ω))
    (L := fun _ => (0:ℝ)) (L' := fun _ _ => (0:ℝ))
    (fun n => integrable_frozenBilinear pair.left wc pair.right zc T n meas hw.bdd x y)
    (fun k n => integrable_frozenBilinear pair.left wc pair.right zc T n meas hw.bdd _ _)
    (fun _ => integrable_const _) (fun _ => by simp)
    (fun k n => integral_abs_frozenBilinear_sub_le pair.left wc pair.right zc T n hw.nonneg
      meas hw.bdd _ _ _ _)
    (tendsto_approxError C hu hv)
    (by simp only [sub_self, abs_zero, integral_zero]; exact tendsto_const_nhds)
    (fun k => by
      simpa only [sub_zero, gridIncr] using tendsto_covariation_cross pair wc zc T hw
        (u k).good (v k).good (u k).rep (v k).rep)
  simpa only [sub_zero, gridIncr] using key

end TST.Predictable
