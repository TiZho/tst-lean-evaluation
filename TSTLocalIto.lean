/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-MathFin.
Modified for TST. The pathwise assembly below adapts MathFin's CommonItoFormula
to integrable drifts. The probabilistic argument extends TSTFinite by localization.
-/
module
public import TSTPredictable

@[expose] public section
noncomputable section
namespace TST.LocalIto
open MeasureTheory ProbabilityTheory Filter Topology MathFin.FilteredIto
open CommonIto CommonNoise CommonL2 CommonPredictable CommonIntegral CommonProcess
  CommonProcessGeneral CommonContinuous CommonLocality CommonStopping CommonRiemann CommonCovariation
open MathFin (unifPart unifPart_le_T unifPart_zero eventually_abs_sub_unifPart_lt)
open scoped NNReal
local notation "leb" => MathFin.ItoIntegralL2.timeMeasure

/-- **Pathwise assembly of Itô's formula.** For a fixed path, given the limits of the
Riemann–Stieltjes sums and of the martingale covariation sums along a subsequence of uniform
partitions, the Taylor expansion of `f(Y_T) − f(y)` yields Itô's formula. -/
theorem assemble_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    {f : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hf : ItoTest f C₁ C₂)
    {y : ι → ℝ} {Y : ℝ≥0 → ι → ℝ} {MB MZ a : ι → ℝ≥0 → ℝ}
    (hYeq : ∀ i, ∀ t ≤ T, Y t i = y i + ∫ s in Set.Ioc 0 t, a i s ∂leb + MB i t + MZ i t)
    (haI : ∀ i, IntegrableOn (a i) (Set.Ioc 0 T) leb)
    (hMB : ∀ i, ContinuousOn (MB i) (Set.Icc 0 T)) (hMZ : ∀ i, ContinuousOn (MZ i) (Set.Icc 0 T))
    (hYc : ∀ i, ContinuousOn (fun t ↦ Y t i) (Set.Icc 0 T))
    (hMB0 : ∀ i, MB i 0 = 0) (hMZ0 : ∀ i, MZ i 0 = 0)
    {ns : ℕ → ℕ} (hns : StrictMono ns) {IR : ι → ℝ} {LQ : ι → ι → ℝ} {LQ1 : ι → ℝ}
    (hRS : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j)) *
        (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))) atTop (𝓝 (IR i)))
    (hQ : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        pd2 f i k (Y (unifPart T (ns m) j))
          * (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))
          * (gridIncr T (ns m) j (MB k) + gridIncr T (ns m) j (MZ k))) atTop (𝓝 (LQ i k)))
    (hQ1 : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))
          * (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))) atTop (𝓝 (LQ1 i))) :
    f (Y T) = f y + ∑ i, ∫ s in Set.Ioc 0 T, pd f i (Y s) * a i s ∂leb
      + ∑ i, IR i + (1 / 2) * ∑ i, ∑ k, LQ i k := by
  have hYcv : ContinuousOn Y (Set.Icc 0 T) := continuousOn_pi.mpr hYc
  -- increments of the coordinates
  have hdec : ∀ n j, j < n → ∀ i, gridIncr T n j (fun t ↦ Y t i)
      = gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
        + (gridIncr T n j (MB i) + gridIncr T n j (MZ i)) := by
    intro n j hj i
    simp only [gridIncr]
    rw [hYeq i _ (unifPart_le_T (Nat.succ_le_of_lt hj)), hYeq i _ (unifPart_le_T hj.le)]
    ring
  have hY0 : Y 0 = y := by
    funext i
    rw [hYeq i 0 zero_le, hMB0, hMZ0]
    simp
  -- the per-cell Taylor identity
  have hstep : ∀ n j, j < n → f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j)) =
      ∑ i, pd f i (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, pd f i (Y (unifPart T n j)) * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))
      + (1 / 2) * ∑ i, ∑ k, (pd2 f i k (Y (unifPart T n j))
            * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))
            * (gridIncr T n j (MB k) + gridIncr T n j (MZ k))
          + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ MB i t + MZ i t)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))
          - fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))) := by
    intro n j hj
    have hd : ∀ i, (Y (unifPart T n (j + 1)) - Y (unifPart T n j)) i
        = gridIncr T n j (fun t ↦ Y t i) := fun i => rfl
    have e1 : fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
        = ∑ i, pd f i (Y (unifPart T n j))
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ i, pd f i (Y (unifPart T n j)) * (gridIncr T n j (MB i) + gridIncr T n j (MZ i)) := by
      rw [fderiv_apply_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd i, hdec n j hj i]
      simp only [pd]
      ring
    have e2 : fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
          (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
        = ∑ i, ∑ k, (pd2 f i k (Y (unifPart T n j))
              * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))
              * (gridIncr T n j (MB k) + gridIncr T n j (MZ k))
            + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
              * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
            + pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ MB i t + MZ i t)
              * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb)) := by
      rw [fderiv2_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [hd]
      have hi := hdec n j hj i
      have hk := hdec n j hj k
      have hm : gridIncr T n j (fun t ↦ MB i t + MZ i t)
          = gridIncr T n j (MB i) + gridIncr T n j (MZ i) := by
        simp only [gridIncr]; ring
      simp only [pd2]
      linear_combination (gridIncr T n j (fun t ↦ Y t k)
          * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j)) (Pi.single i 1) (Pi.single k 1)) * hi
        + (fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j)) (Pi.single i 1) (Pi.single k 1)
          * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))) * hk
        - (fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j)) (Pi.single i 1) (Pi.single k 1)
          * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb)) * hm
    rw [e1, e2]
    ring
  -- the telescoped identity
  have hid : ∀ n, 0 < n → f (Y T) - f y =
      ∑ i, ∑ j ∈ Finset.range n, pd f i (Y (unifPart T n j))
          * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, ∑ j ∈ Finset.range n, pd f i (Y (unifPart T n j))
          * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))
      + (1 / 2) * ∑ i, ∑ k, (∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j))
            * (gridIncr T n j (MB i) + gridIncr T n j (MZ i))
            * (gridIncr T n j (MB k) + gridIncr T n j (MZ k))
          + ∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j)) * gridIncr T n j (fun t ↦ Y t k)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ j ∈ Finset.range n, pd2 f i k (Y (unifPart T n j))
            * gridIncr T n j (fun t ↦ MB i t + MZ i t)
            * gridIncr T n j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + ∑ j ∈ Finset.range n, (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))
          - fderiv ℝ f (Y (unifPart T n j)) (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))
              (Y (unifPart T n (j + 1)) - Y (unifPart T n j))) := by
    intro n hn
    have htel : f (Y T) - f y
        = ∑ j ∈ Finset.range n, (f (Y (unifPart T n (j + 1))) - f (Y (unifPart T n j))) := by
      rw [Finset.sum_range_sub (fun j ↦ f (Y (unifPart T n j))), upart_self T hn,
        unifPart_zero, hY0]
    rw [htel, Finset.sum_congr rfl fun j hj => hstep n j (Finset.mem_range.mp hj)]
    exact sum_reorg n _ _ _ _ _ _
  -- pathwise drift limits
  have hDA : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
      * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, pd f i (Y s) * a i s ∂leb)) := fun i =>
    (tendsto_drift_riemann (g := fun s ↦ pd f i (Y s))
      ((hf.continuous_pd i).comp_continuousOn hYcv) (haI i)).comp hns.tendsto_atTop
  have hE1 : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      pd2 f i k (Y (unifPart T (ns m) j)) * gridIncr T (ns m) j (fun t ↦ Y t k)
        * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)) atTop (𝓝 0) :=
    fun i k => (tendsto_drift_cross (g := fun s ↦ pd2 f i k (Y s))
      (fun t => hf.abs_pd2_le i k (Y t)) (hYc k) (haI i)).comp hns.tendsto_atTop
  have hE2 : ∀ i k, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      pd2 f i k (Y (unifPart T (ns m) j)) * gridIncr T (ns m) j (fun t ↦ MB i t + MZ i t)
        * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb)) atTop (𝓝 0) :=
    fun i k => (tendsto_drift_cross (g := fun s ↦ pd2 f i k (Y s))
      (fun t => hf.abs_pd2_le i k (Y t)) ((hMB i).add (hMZ i)) (haI k)).comp hns.tendsto_atTop
  -- the squared increments converge along the subsequence
  have hSQ : Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2) atTop (𝓝 (∑ i, LQ1 i)) := by
    have hi1 : ∀ i, Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
        gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2) atTop (𝓝 (LQ1 i)) := by
      intro i
      have h1 := (tendsto_drift_cross (g := fun _ ↦ (1 : ℝ)) (C := 1) (fun _ => by simp)
        (hYc i) (haI i)).comp hns.tendsto_atTop
      have h2 := (tendsto_drift_cross (g := fun _ ↦ (1 : ℝ)) (C := 1) (fun _ => by simp)
        ((hMB i).add (hMZ i)) (haI i)).comp hns.tendsto_atTop
      have := ((hQ1 i).add h1).add h2
      rw [add_zero, add_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi := hdec (ns m) j (Finset.mem_range.mp hj) i
      simp only [gridIncr, Pi.add_apply] at hi ⊢
      linear_combination (-(Y (unifPart T (ns m) (j + 1)) i - Y (unifPart T (ns m) j) i
        + ((MB i (unifPart T (ns m) (j + 1)) - MB i (unifPart T (ns m) j))
          + (MZ i (unifPart T (ns m) (j + 1)) - MZ i (unifPart T (ns m) j))))) * hi
    refine (tendsto_finsetSum Finset.univ fun i _ => hi1 i).congr fun m => ?_
    exact Finset.sum_comm
  -- the Taylor remainders vanish along the subsequence
  have hrem : Tendsto (fun m ↦ ∑ j ∈ Finset.range (ns m),
      (f (Y (unifPart T (ns m) (j + 1))) - f (Y (unifPart T (ns m) j))
        - fderiv ℝ f (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
        - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)))) atTop (𝓝 0) := by
    set K := |∑ i, LQ1 i| + 1 with hKdef
    have hK : 0 < K := by positivity
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      (hSQ.eventually (gt_mem_nhds (lt_add_one (∑ i, LQ1 i))))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδR⟩ := taylor_two_uniform hf.contDiff hf.unif
      (ε := ε / (2 * K)) (by positivity)
    have hsmall : ∀ᶠ n in atTop, ∀ i, ∀ j < n, |gridIncr T n j (fun t ↦ Y t i)| < δ :=
      Filter.eventually_all.mpr fun i => eventually_abs_sub_unifPart_lt T (hYc i) hδ
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hns.tendsto_atTop.eventually hsmall)
    refine ⟨max M₀ M₁, fun m hm => ?_⟩
    have hsm := hM₁ m (le_of_max_le_right hm)
    have hsq := hM₀ m (le_of_max_le_left hm)
    rw [Real.dist_eq, sub_zero]
    have hSQK : ∑ j ∈ Finset.range (ns m), ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 ≤ K := by
      have := le_abs_self (∑ i, LQ1 i)
      exact hsq.le.trans (by linarith)
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (ns m),
            ε / (2 * K) * ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnorm : ‖Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)‖ < δ :=
            (pi_norm_lt_iff hδ).mpr fun i => by
              rw [Real.norm_eq_abs]; exact hsm i j (Finset.mem_range.mp hj)
          have key := hδR (Y (unifPart T (ns m) j))
            (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j)) hnorm
          have e : Y (unifPart T (ns m) j) + (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns
                m) j))
              = Y (unifPart T (ns m) (j + 1)) := by abel
          rw [e] at key
          exact key.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) (by positivity))
      _ = ε / (2 * K) * ∑ j ∈ Finset.range (ns m),
            ∑ i, gridIncr T (ns m) j (fun t ↦ Y t i) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ε / (2 * K) * K := by gcongr
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  -- combine
  have hL := (((tendsto_finsetSum Finset.univ fun i _ => hDA i).add
      (tendsto_finsetSum Finset.univ fun i _ => hRS i)).add
      ((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ =>
        ((hQ i k).add (hE1 i k)).add (hE2 i k)).const_mul (1 / 2))).add hrem
  simp only [add_zero] at hL
  have hconst : Tendsto (fun m ↦ ∑ i, ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
          * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
      + ∑ i, ∑ j ∈ Finset.range (ns m), pd f i (Y (unifPart T (ns m) j))
          * (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))
      + (1 / 2) * ∑ i, ∑ k, (∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * (gridIncr T (ns m) j (MB i) + gridIncr T (ns m) j (MZ i))
            * (gridIncr T (ns m) j (MB k) + gridIncr T (ns m) j (MZ k))
          + ∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * gridIncr T (ns m) j (fun t ↦ Y t k)
            * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a i s ∂leb)
          + ∑ j ∈ Finset.range (ns m), pd2 f i k (Y (unifPart T (ns m) j))
            * gridIncr T (ns m) j (fun t ↦ MB i t + MZ i t)
            * gridIncr T (ns m) j (fun t ↦ ∫ s in Set.Ioc 0 t, a k s ∂leb))
      + ∑ j ∈ Finset.range (ns m), (f (Y (unifPart T (ns m) (j + 1))) - f (Y (unifPart T (ns m) j))
          - fderiv ℝ f (Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
          - (1 / 2) * fderiv ℝ (fderiv ℝ f) (Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))
              (Y (unifPart T (ns m) (j + 1)) - Y (unifPart T (ns m) j))))
      atTop (𝓝 (f (Y T) - f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hid (ns m) (lt_of_lt_of_le hm (hns.id_le m))
  have huniq := tendsto_nhds_unique hconst hL
  linarith

open Finset TST.Predictable
variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- A local Itô representation on a compact horizon. The coefficients and the
equation are only required to agree with the L² kernels eventually on each
path, as for stopping times tending to infinity. No limit of Riemann sums,
covariation identity or formula for a transformed state is assumed. -/
structure Diffusion (I J : Type*) [Fintype J] (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ≥0) where
  W : J → ℝ≥0 → Ω → ℝ
  law : ∀ j, IsFilteredPreBrownian (W j) ℱ μ
  wc : ∀ j ω, Continuous fun t => W j t ω
  pair : ∀ j l, j ≠ l → IndependentPair ℱ (W j) (W l) μ
  X : I → ℝ≥0 → Ω → ℝ
  x : Ω → I → ℝ
  a : I → ℝ≥0 → Ω → ℝ
  b : I → J → ℝ≥0 → Ω → ℝ
  φ : ℕ → I → J → Kernel ℱ μ T
  proc : ∀ i, ContProcess ℱ μ T (X i)
  drift : ∀ᵐ ω ∂μ, ∀ i, Integrable (fun t => a i t ω) (timeMeasureT T)
  localize : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
    (∀ i j, (fun s => φ n i j (s,ω)) =ᵐ[timeMeasureT T] fun s => b i j s ω) ∧
    ∀ i, ∀ t ≤ T, X i t ω = x ω i + ∫ s in Set.Ioc 0 t, a i s ω ∂leb
      + ∑ j, itoContinuousMod T (law j).measurable_eval (φ n i j) t ω

/-- A stopped representation of the *original* equation suffices. For each
level we only need the equation up to the cutoff and a predictable L²
representative for the amplitude there. The cutoff may depend on the path.
In the global L² case take all cutoffs equal to T. -/
def ofStopped [Fintype I] [Fintype J] (W : J → ℝ≥0 → Ω → ℝ)
    (law : ∀ j, IsFilteredPreBrownian (W j) ℱ μ)
    (wc : ∀ j ω, Continuous fun t => W j t ω)
    (pair : ∀ j l, j ≠ l → IndependentPair ℱ (W j) (W l) μ)
    (X : I → ℝ≥0 → Ω → ℝ) (x : Ω → I → ℝ)
    (a : I → ℝ≥0 → Ω → ℝ) (b : I → J → ℝ≥0 → Ω → ℝ)
    (proc : ∀ i, ContProcess ℱ μ T (X i))
    (drift : ∀ᵐ ω ∂μ, ∀ i, Integrable (fun t => a i t ω) (timeMeasureT T))
    (τ : ℕ → Ω → ℝ≥0) (exhaust : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, T ≤ τ n ω)
    (φ : ℕ → I → J → Kernel ℱ μ T)
    (rep : ∀ n i j, ∀ᵐ p ∂(timeMeasureT T).prod μ,
      p.1 ≤ τ n p.2 → φ n i j p = b i j p.1 p.2)
    (eq : ∀ n, ∀ᵐ ω ∂μ, ∀ i, ∀ t ≤ T, t ≤ τ n ω →
      X i t ω = x ω i + ∫ s in Set.Ioc 0 t, a i s ω ∂leb
        + ∑ j, itoContinuousMod T (law j).measurable_eval (φ n i j) t ω) :
    Diffusion I J ℱ μ T where
  W := W
  law := law
  wc := wc
  pair := pair
  X := X
  x := x
  a := a
  b := b
  φ := φ
  proc := proc
  drift := drift
  localize := by
    have sections (n i j) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
        t ≤ τ n ω → φ n i j (t,ω) = b i j t ω := by
      have swap : ∀ᵐ p ∂μ.prod (timeMeasureT T),
          p.2 ≤ τ n p.1 → φ n i j (p.2,p.1) = b i j p.2 p.1 :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae (rep n i j)
      exact Measure.ae_ae_of_ae_prod swap
    have all := ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr (sections n i)
    filter_upwards [exhaust, all, ae_all_iff.mpr eq] with ω hl hs he
    filter_upwards [hl] with n hn
    refine ⟨fun i j => ?_, fun i t ht => he n i t ht (ht.trans hn)⟩
    filter_upwards [hs n i j, ae_restrict_mem measurableSet_Ioc] with t h ht
    exact h (ht.2.trans hn)

variable [Fintype J] (D : Diffusion I J ℱ μ T) (N : ℕ)
def M (i : I) (j : J) (ω : Ω) (t : ℝ≥0) :=
  itoContinuousMod T (D.law j).measurable_eval (D.φ N i j) t ω

private def Vanishes (μ : Measure Ω) (e : ℕ → Ω → ℝ) :=
  (∀ n, Integrable (e n) μ) ∧ Tendsto (fun n => ∫ ω, |e n ω| ∂μ) atTop (𝓝 0)

variable {w : ℝ≥0 → Ω → ℝ} {C : ℝ}
def noise (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) (ω : Ω) :=
  itoIntegralCLMT (D.law j) T (mulKernel T hw.pred hw.bdd (D.φ N i j)) ω

private def rs (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) (n : ℕ) (ω : Ω) :=
  (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (M D N i j ω)) - noise D N hw i j ω

private theorem rs_ok (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) :
    Vanishes μ (rs D N hw i j) := by
  have h (n) : MemLp (rs D N hw i j n) 2 μ :=
    (memLp_rs (D.law j) (D.wc j) T n hw (D.φ N i j)).sub (Lp.memLp _)
  refine ⟨fun n => (h n).integrable (by norm_num), squeeze_zero
    (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n =>
      MathFin.integral_abs_le_sqrt_integral_sq (h n)) ?_⟩
  have e := tendsto_riemannStieltjes (D.law j) T (D.law j).measurable_eval (D.wc j)
    hw.adapted hw.pred hw.bdd hw.cont (D.φ N i j)
  simpa only [Real.sqrt_zero, rs, noise, M, gridIncr] using e.sqrt

variable [DecidableEq J]
def cov (w : ℝ≥0 → Ω → ℝ) (i k : I) (j : J) (ω : Ω) :=
  ∫ s in Set.Ioc 0 T, w s ω * D.φ N i j (s,ω) * D.φ N k j (s,ω) ∂leb

private def qe (w : ℝ≥0 → Ω → ℝ) (i k : I) (j l : J) (n : ℕ) (ω : Ω) :=
  (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (M D N i j ω)
    * gridIncr T n p (M D N k l ω)) - (if j = l then cov D N w i k j ω else 0)

omit [DecidableEq J] in
private theorem ker (i : I) (j : J) :
    ⇑(D.φ N i j) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => D.φ N i j (p.1,p.2) :=
  EventuallyEq.rfl

private theorem qe_ok (hw : GoodProcess ℱ μ T w C) (i k : I) (j l : J) :
    Vanishes μ (qe D N w i k j l) := by
  have hi := fun n => integrable_frozenBilinear (D.law j) (D.wc j) (D.law l) (D.wc l)
    T n (fun t => (hw.adapted t).mono (ℱ.le t) le_rfl) hw.bdd (D.φ N i j) (D.φ N k l)
  unfold Vanishes qe
  by_cases e : j = l
  · subst l
    simp only [ite_true]
    exact ⟨fun n => (hi n).sub (integrable_timeIntegral_mul T hw (ker D N i j) (ker D N k j)),
      same_driver (D.law j) (D.wc j) hw
        (ker D N i j) (ker D N k j)⟩
  · simp only [ite_eq_right e, sub_zero]
    exact ⟨hi, cross_driver (D.pair j l e) (D.wc j) (D.wc l) hw (D.φ N i j) (D.φ N k l)⟩

omit [IsProbabilityMeasure μ] in
private theorem sum_ok {K : Type*} [Fintype K] {e : K → ℕ → Ω → ℝ}
    (he : ∀ k, Vanishes μ (e k)) : Vanishes μ (fun n ω => ∑ k, e k n ω) := by
  have hi n := integrable_finsetSum univ (fun k _ => (he k).1 n)
  refine ⟨hi, squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (g :=
    fun n => ∑ k, ∫ ω, |e k n ω| ∂μ) ?_ ?_⟩
  · intro n
    rw [← integral_finsetSum _ (fun k _ => ((he k).1 n).abs)]
    exact integral_mono (hi n).abs (integrable_finsetSum _ fun k _ => ((he k).1 n).abs)
      (fun ω => abs_sum_le_sum_abs _ _)
  · simpa using tendsto_finsetSum univ (fun k _ => (he k).2)

def total (i : I) (ω : Ω) (t : ℝ≥0) := ∑ j, M D N i j ω t

omit [DecidableEq J] in
private theorem rs_sum (hw : GoodProcess ℱ μ T w C) (i : I) (n : ℕ) (ω : Ω) :
    ∑ j, rs D N hw i j n ω =
      (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (total D N i ω)) -
        ∑ j, noise D N hw i j ω := by
  simp only [rs, sum_sub_distrib]
  rw [sum_comm]
  simp only [gridIncr, total, ← sum_sub_distrib, mul_sum]

private theorem qe_sum (w : ℝ≥0 → Ω → ℝ) (i k : I) (n : ℕ) (ω : Ω) :
    ∑ j, ∑ l, qe D N w i k j l n ω =
      (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (total D N i ω)
        * gridIncr T n p (total D N k ω)) - ∑ j, cov D N w i k j ω := by
  simp only [qe, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  simp_rw [sum_comm (s := univ) (t := range n)]
  simp only [gridIncr, total, ← sum_sub_distrib, ← mul_sum, ← sum_mul]

variable [Fintype I] [DecidableEq I]
abbrev state (t : ℝ≥0) (ω : Ω) (i : I) := D.X i t ω
def first (H : (I → ℝ) → ℝ) (i : I) (t : ℝ≥0) (ω : Ω) := pd H i (state D t ω)
def second (H : (I → ℝ) → ℝ) (i k : I) (t : ℝ≥0) (ω : Ω) := pd2 H i k (state D t ω)
variable {H : (I → ℝ) → ℝ} {A B : ℝ}

def stochastic (hf : ItoTest H A B) (ω : Ω) :=
  ∑ i, ∑ j, noise D N (goodProcess_pd D.proc hf i) i j ω

def compensator (H : (I → ℝ) → ℝ) (ω : Ω) :=
  (∑ i, ∫ s in Set.Ioc 0 T, first D H i s ω * D.a i s ω ∂leb) +
    (1 / 2) * ∑ i, ∑ k, ∑ j, cov D N (second D H i k) i k j ω

/-- At each level the equation is needed only on the paths where it holds. -/
theorem on_level (hf : ItoTest H A B) :
    ∀ᵐ ω ∂μ, (∀ i, ∀ t ≤ T, D.X i t ω = D.x ω i +
      ∫ s in Set.Ioc 0 t, D.a i s ω ∂leb + total D N i ω t) →
    H (state D T ω) = H (D.x ω) + compensator D N H ω + stochastic D N hf ω := by
  let E : I ⊕ (I × I) ⊕ I → ℕ → Ω → ℝ := Sum.elim
    (fun i n ω => ∑ j, rs D N (goodProcess_pd D.proc hf i) i j n ω)
    (Sum.elim (fun ik n ω => ∑ j, ∑ l, qe D N (fun t ω => pd2 H ik.1 ik.2 (state D t ω)) ik.1 ik.2 j l n ω)
      (fun i n ω => ∑ j, ∑ l, qe D N (fun _ _ => 1) i i j l n ω))
  have he : ∀ k, Vanishes μ (E k) := by
    rintro (i | ik | i)
    · exact sum_ok fun j => rs_ok D N (goodProcess_pd D.proc hf i) i j
    · exact sum_ok fun j => sum_ok fun l =>
        qe_ok D N (goodProcess_pd2 D.proc hf ik.1 ik.2) ik.1 ik.2 j l
    · exact sum_ok fun j => sum_ok fun l => qe_ok D N (goodProcess_one T) i i j l
  obtain ⟨ns, hn, hae⟩ := exists_subseq_ae_of_integral_abs_fintype
    (fun k => (he k).1) (fun k => (he k).2)
  have hc : ∀ᵐ ω ∂μ, ∀ i j, ContinuousOn (M D N i j ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      itoContinuousMod_continuousOn (D.law j) T (D.law j).measurable_eval (D.wc j) (D.φ N i j)
  have hz : ∀ᵐ ω ∂μ, ∀ i j, M D N i j ω 0 = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      itoContinuousMod_zero_ae (D.law j) T (D.wc j) (D.φ N i j)
  filter_upwards [D.drift, hc, hz, ae_all_iff.mpr (fun i => (D.proc i).cont), hae]
    with ω ha cont zero xc lim eq
  have key := assemble_integrable hf (y := D.x ω) (Y := fun t => state D t ω)
    (MB := fun i => total D N i ω) (MZ := fun _ _ => 0) (a := fun i s => D.a i s ω)
    (IR := fun i => ∑ j, noise D N (goodProcess_pd D.proc hf i) i j ω)
    (LQ := fun i k => ∑ j, cov D N (fun t ω => pd2 H i k (state D t ω)) i k j ω)
    (LQ1 := fun i => ∑ j, cov D N (fun _ _ => 1) i i j ω)
    (fun i t ht => by rw [add_zero]; exact eq i t ht) ha
    (fun i => continuousOn_finsetSum _ fun j _ => cont i j) (fun _ => continuousOn_const)
    xc (fun i => sum_eq_zero fun j _ => zero i j) (fun _ => rfl) hn
    (by
      intro i
      have h := lim (Sum.inl i)
      simp only [E, Sum.elim_inl, rs_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul] using h)
    (by
      intro i k
      have h := lim (Sum.inr (Sum.inl (i,k)))
      simp only [E, Sum.elim_inl, Sum.elim_inr, qe_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul] using h)
    (by
      intro i
      have h := lim (Sum.inr (Sum.inr i))
      simp only [E, Sum.elim_inr, qe_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul] using h)
  unfold compensator stochastic first second
  rw [key]
  ring

open FiniteIto (cut cut_test cut_near real_time)

def correction (H : (I → ℝ) → ℝ) (ω : Ω) :=
  (∑ i, ∫ s in Set.Ioc 0 T, first D H i s ω * D.a i s ω ∂leb) +
    (1 / 2) * ∑ i, ∑ k, ∑ j, ∫ s in Set.Ioc 0 T,
      second D H i k s ω * D.b i j s ω * D.b k j s ω ∂leb

def clippedNoise (h : ContDiff ℝ 2 H) (n : ℕ) :=
  stochastic D n (cut_test h n).choose_spec.choose_spec

/-- Limite des intégrales d'Itô des gradients tronqués, à horizon fixé. -/
def localNoise (h : ContDiff ℝ 2 H) (ω : Ω) :=
  limUnder atTop (fun n => clippedNoise D h n ω)

theorem stabilizes (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      clippedNoise D h n ω = H (state D T ω) - H (D.x ω) - correction D H ω := by
  have allcuts := ae_all_iff.mpr (fun n => on_level D n (cut_test h n).choose_spec.choose_spec)
  filter_upwards [D.localize, allcuts, ae_all_iff.mpr (fun i => (D.proc i).cont)] with ω loc hall hc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr hc
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn cv).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (max r ‖D.x ω‖)
  filter_upwards [eventually_ge_atTop N, loc] with n hn hloc
  have bound : max r ‖D.x ω‖ < (n:ℝ)+1 := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have near (t) (ht : t ∈ Set.Icc 0 T) : cut H n =ᶠ[𝓝 (state D t ω)] H :=
    cut_near n ((hr _ ⟨t, ht, rfl⟩).trans_lt ((le_max_left _ _).trans_lt bound))
  have init := cut_near (H := H) n ((le_max_right _ _).trans_lt bound)
  have ce : compensator D n (cut H n) ω = correction D H ω := by
    unfold compensator correction
    congr 1
    · apply sum_congr rfl
      intro i _
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [first, pd]
      rw [(near t (Set.Ioc_subset_Icc_self ht)).fderiv_eq]
    · congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      unfold cov
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hloc.1 i j, hloc.1 k j] with t ht he hf
      dsimp only [second, pd2]
      rw [((near t (Set.Ioc_subset_Icc_self ht)).fderiv (𝕜 := ℝ)).fderiv_eq, he, hf]
  have e := hall n hloc.2
  rw [(near T ⟨zero_le,le_rfl⟩).eq_of_nhds, init.eq_of_nhds, ce] at e
  unfold clippedNoise
  linarith

theorem local_ito (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, H (state D T ω) = H (D.x ω) + correction D H ω + localNoise D h ω := by
  filter_upwards [stabilizes D h] with ω he
  have ht : Tendsto (fun n => clippedNoise D h n ω) atTop
      (𝓝 (H (state D T ω) - H (D.x ω) - correction D H ω)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm he)
  unfold localNoise
  rw [ht.limUnder_eq]
  ring

omit [DecidableEq J] in
theorem level_centered (hf : ItoTest H A B) :
    Integrable (stochastic D N hf) μ ∧ ∫ ω, stochastic D N hf ω ∂μ = 0 := by
  have int i j : Integrable (noise D N (goodProcess_pd D.proc hf i) i j) μ :=
    (Lp.memLp _).integrable one_le_two
  have row i := integrable_finsetSum univ fun j _ => int i j
  refine ⟨integrable_finsetSum univ fun i _ => row i, ?_⟩
  unfold stochastic
  rw [integral_finsetSum _ fun i _ => row i]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => int i j]
  exact sum_eq_zero fun j _ => integral_itoIntegralCLM_T (D.law j) T (D.law j).measurable_eval _

/-- Domination is one sufficient condition for a centered local integral.
Pathwise stabilization alone would not justify interchanging limit and mean. -/
theorem centered_of_dominated (h : ContDiff ℝ 2 H) {B : Ω → ℝ} (int : Integrable B μ)
    (dom : ∀ n, ∀ᵐ ω ∂μ, ‖clippedNoise D h n ω‖ ≤ B ω) :
    Integrable (localNoise D h) μ ∧ ∫ ω, localNoise D h ω ∂μ = 0 := by
  have level n := level_centered D n (cut_test h n).choose_spec.choose_spec
  have meas (n) : AEStronglyMeasurable (clippedNoise D h n) μ :=
    (level n).1.aestronglyMeasurable
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => clippedNoise D h n ω) atTop (𝓝 (localNoise D h ω)) := by
    filter_upwards [stabilizes D h] with ω hs
    have l : Tendsto (fun n => clippedNoise D h n ω) atTop
        (𝓝 (H (state D T ω) - H (D.x ω) - correction D H ω)) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm hs)
    unfold localNoise
    rw [l.limUnder_eq]
    exact l
  constructor
  · apply int.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim)
    filter_upwards [lim, ae_all_iff.mpr dom] with ω l hb
    exact le_of_tendsto l.norm (Eventually.of_forall hb)
  · apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence B meas int dom lim)
    exact tendsto_const_nhds.congr (fun n => (level n).2.symm)

open Matrix

def generator (H : (I → ℝ) → ℝ) (s : ℝ≥0) (ω : Ω) :=
  let S : Matrix I J ℝ := fun i j => D.b i j s ω
  let Q : Matrix I I ℝ := fun i k => second D H i k s ω
  (∑ i, first D H i s ω * D.a i s ω) + (1/2) * (S * Sᵀ * Q).trace

omit [DecidableEq J] in
theorem generator_eq (H : (I → ℝ) → ℝ) (s : ℝ≥0) (ω : Ω) :
    generator D H s ω = (∑ i, first D H i s ω * D.a i s ω) +
      (1/2) * ∑ i, ∑ k, ∑ j, second D H i k s ω * D.b i j s ω * D.b k j s ω := by
  unfold generator
  dsimp only
  rw [Generator.diffusion_trace (fun i j => D.b i j s ω) (fun i k => second D H i k s ω)]
  congr 2
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  change D.b i j s ω * (second D H i k s ω * D.b k j s ω) = _
  ring

private theorem mult_int {g a : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (ha : Integrable a (timeMeasureT T)) : Integrable (fun s => g s * a s) (timeMeasureT T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ha.bdd_mul (c := C)
    ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hC s (Set.Ioc_subset_Icc_self hs))

omit [DecidableEq J] [DecidableEq I] in
theorem products_integrable :
    ∀ᵐ ω ∂μ, ∀ i k j, Integrable (fun t => D.b i j t ω * D.b k j t ω) (timeMeasureT T) := by
  have pair (n i k j) : Integrable (fun p => D.φ n i j p * D.φ n k j p) ((timeMeasureT T).prod μ) :=
    integrable_of_integrable_trim ℱ.predictable_le_prod
      ((Lp.memLp (D.φ n i j)).integrable_mul (Lp.memLp (D.φ n k j)))
  have all := ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    ae_all_iff.mpr fun j => (pair n i k j).prod_left_ae
  filter_upwards [D.localize, all] with ω hl hi i k j
  obtain ⟨n, hn⟩ := hl.exists
  apply (hi n i k j).congr
  filter_upwards [hn.1 i j, hn.1 k j] with t hx hy
  exact congrArg₂ (· * ·) hx hy

omit [DecidableEq J] in
theorem correction_eq (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, Integrable (fun s => generator D H s ω) (timeMeasureT T) ∧
      correction D H ω = ∫ s in (0:ℝ)..(T:ℝ), generator D H s.toNNReal ω := by
  filter_upwards [D.drift, products_integrable D, ae_all_iff.mpr (fun i => (D.proc i).cont)]
    with ω ha bc xc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr xc
  have d : ContDiff ℝ 1 (fderiv ℝ H) := h.fderiv_right (by norm_num)
  have p i : ContinuousOn (fun t => first D H i t ω) (Set.Icc 0 T) :=
    (d.continuous.comp_continuousOn cv).clm_apply continuousOn_const
  have q i k : ContinuousOn (fun t => second D H i k t ω) (Set.Icc 0 T) :=
    (((d.continuous_fderiv (by norm_num)).comp_continuousOn cv).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  have u i := mult_int (p i) (ha i)
  have v i k j : Integrable (fun t => second D H i k t ω * D.b i j t ω * D.b k j t ω)
      (timeMeasureT T) := by simpa only [mul_assoc] using mult_int (q i k) (bc i k j)
  have v₁ i k := integrable_finsetSum univ (fun j _ => v i k j)
  have v₂ i := integrable_finsetSum univ (fun k _ => v₁ i k)
  constructor
  · simp_rw [generator_eq]
    exact (integrable_finsetSum _ fun i _ => u i).add
      ((integrable_finsetSum _ fun i _ => v₂ i).const_mul _)
  unfold timeMeasureT at u v v₁ v₂
  rw [← real_time (fun s => generator D H s ω)]
  simp_rw [generator_eq]
  rw [integral_add (integrable_finsetSum _ fun i _ => u i)
    ((integrable_finsetSum _ fun i _ => v₂ i).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => u i), integral_finsetSum _ (fun i _ => v₂ i)]
  unfold correction
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => v₁ i k)]
  exact sum_congr rfl fun k _ => (integral_finsetSum _ (fun j _ => v i k j)).symm

open CommonHorizon

omit [DecidableEq J] [DecidableEq I] in
private theorem same_level {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, ∀ n i j,
      ((fun s => restrictKernel ht (D.φ n i j) (s,ω)) =ᵐ[timeMeasureT t]
        fun s => D.φ n i j (s,ω)) ∧ ∀ s ≤ t,
      itoContinuousMod t (D.law j).measurable_eval (restrictKernel ht (D.φ n i j)) s ω =
        M D n i j ω s := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have eq : ∀ᵐ p ∂μ.prod (timeMeasureT t),
      restrictKernel ht (D.φ n i j) (p.2,p.1) = D.φ n i j (p.2,p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (ae_of_ae_trim ℱ.predictable_le_prod (coeFn_restrictKernel ht (D.φ n i j)))
  exact (Measure.ae_ae_of_ae_prod eq).and
    (itoContinuousMod_restrictKernel (D.law j) (D.wc j) ht (D.φ n i j))

/-- The same representation restricted to a deterministic time. -/
def restrictTime {t : ℝ≥0} (ht : t ≤ T) : Diffusion I J ℱ μ t where
  W := D.W
  law := D.law
  wc := D.wc
  pair := D.pair
  X := D.X
  x := D.x
  a := D.a
  b := D.b
  φ n i j := restrictKernel ht (D.φ n i j)
  proc i := ⟨(D.proc i).adapted, (D.proc i).pred, (D.proc i).cont.mono fun _ h =>
    h.mono (Set.Icc_subset_Icc le_rfl ht)⟩
  drift := D.drift.mono fun _ ha i => (ha i).mono_measure
    (Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right ht))
  localize := by
    filter_upwards [D.localize, same_level D ht] with ω loc same
    filter_upwards [loc] with n hn
    refine ⟨fun i j => (same n i j).1.trans (ae_mono
      (Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right ht)) (hn.1 i j)), ?_⟩
    intro i s hs
    rw [hn.2 i s (hs.trans ht)]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => ((same n i j).2 s hs).symm)

def value (H : (I → ℝ) → ℝ) (t : ℝ) (ω : Ω) := H (state D t.toNNReal ω)
def rate (H : (I → ℝ) → ℝ) (t : ℝ) (ω : Ω) := generator D H t.toNNReal ω

omit [DecidableEq J] in
theorem regular (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t => value D H t ω) (Set.Icc 0 (T:ℝ)) ∧
      IntervalIntegrable (fun t => rate D H t ω) volume 0 (T:ℝ) := by
  filter_upwards [correction_eq D h, ae_all_iff.mpr (fun i => (D.proc i).cont)] with ω hi xc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr xc
  have ct : ContinuousOn Real.toNNReal (Set.Icc 0 (T:ℝ)) := by fun_prop
  have maps : Set.MapsTo Real.toNNReal (Set.Icc 0 (T:ℝ)) (Set.Icc 0 T) :=
    fun t ht => ⟨zero_le, by simpa using Real.toNNReal_mono ht.2⟩
  refine ⟨(h.continuous.comp_continuousOn cv).comp ct maps, ?_⟩
  let e := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have hm : ((leb).restrict (Set.Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc 0 (T:ℝ)) := by
    ext u hu
    rw [Measure.map_apply e.measurable hu, Measure.restrict_apply (e.measurable hu),
      Measure.restrict_apply hu, MathFin.ItoIntegralL2.timeMeasure, e.comap_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨y,⟨hy,h0,hT⟩,rfl⟩
      exact ⟨hy,h0,hT⟩
    · rintro ⟨hx,h0,hT⟩
      exact ⟨⟨x,h0.le⟩,⟨hx,h0,hT⟩,rfl⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg, IntegrableOn,
    ← hm, e.integrable_map_iff]
  simpa only [Function.comp_def, rate, Real.toNNReal_coe] using! hi.1

/-- A continuous modification of the localized stochastic integral. The
balance holds on one full-measure set simultaneously for all times. -/
theorem process_ito (h : ContDiff ℝ 2 H) :
    ∃ Z : ℝ → Ω → ℝ,
      (∀ (t : ℝ≥0) (ht : t ≤ T), Z t =ᵐ[μ] localNoise (restrictTime D ht) h) ∧
      ∀ᵐ ω ∂μ, ContinuousOn (fun t => Z t ω) (Set.Icc 0 (T:ℝ)) ∧
        ∀ t ∈ Set.Icc 0 (T:ℝ), value D H t ω =
          H (D.x ω) + (∫ s in 0..t, rate D H s ω) + Z t ω := by
  refine ⟨fun t ω => value D H t ω - H (D.x ω) - ∫ s in 0..t, rate D H s ω, ?_, ?_⟩
  · intro t ht
    filter_upwards [local_ito (restrictTime D ht) h, correction_eq (restrictTime D ht) h]
      with ω e c
    rw [c.2] at e
    simp only [value, rate, Real.toNNReal_coe]
    change H (state D t ω) = H (D.x ω) + (∫ s in (0:ℝ)..(t:ℝ), generator D H s.toNNReal ω)
      + localNoise (restrictTime D ht) h ω at e
    rw [e]
    ring
  · filter_upwards [regular D h] with ω hr
    have cp := intervalIntegral.continuousOn_primitive_interval' hr.2 Set.left_mem_uIcc
    rw [Set.uIcc_of_le T.coe_nonneg] at cp
    exact ⟨(hr.1.sub continuousOn_const).sub cp, fun t _ => by ring⟩

omit [DecidableEq J] in
/-- Fubini et centrage du bruit de la version continue. -/
theorem mean_balance {N : ℝ → Ω → ℝ}
    (init : Integrable (fun ω => H (D.x ω)) μ)
    (balance : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc 0 (T:ℝ), value D H t ω =
      H (D.x ω) + (∫ s in 0..t, rate D H s ω) + N t ω)
    (center : ∀ t ∈ Set.Icc 0 (T:ℝ), Integrable (N t) μ ∧ ∫ ω, N t ω ∂μ = 0)
    (hi : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 (T:ℝ))).prod μ)) :
    ∀ t ∈ Set.Icc 0 (T:ℝ), (∫ ω, value D H t ω ∂μ) =
      (∫ ω, H (D.x ω) ∂μ) + ∫ s in 0..t, ∫ ω, rate D H s ω ∂μ := by
  intro t ht
  have it : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right ht.2)) le_rfl)
  rw [integral_congr_ae (balance.mono fun ω e => e t ht)]
  simp_rw [intervalIntegral.integral_of_le ht.1]
  have ir : Integrable (fun ω => ∫ s in Set.Ioc 0 t, rate D H s ω) μ := it.integral_prod_right
  have ia : Integrable (fun ω => H (D.x ω) + ∫ s in Set.Ioc 0 t, rate D H s ω) μ :=
    init.add ir
  rw [integral_add ia (center t ht).1, (center t ht).2, add_zero,
    integral_add init ir, ← integral_integral_swap it]

theorem expected_ito (h : ContDiff ℝ 2 H)
    (init : Integrable (fun ω => H (D.x ω)) μ)
    (center : ∀ t ht, Integrable (localNoise (restrictTime D (t := t) ht) h) μ ∧
      ∫ ω, localNoise (restrictTime D (t := t) ht) h ω ∂μ = 0)
    (hi : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 (T:ℝ))).prod μ)) :
    let v := fun t => ∫ ω, value D H t ω ∂μ
    let g := fun t => ∫ ω, rate D H t ω ∂μ
    (∀ t ∈ Set.Icc 0 (T:ℝ), v t = (∫ ω, H (D.x ω) ∂μ) + ∫ s in 0..t, g s) ∧
    (∀ᵐ t ∂volume, t ∈ Set.Ioo 0 (T:ℝ) → HasDerivAt v (g t) t) ∧
    (∀ t ∈ Set.Ioo 0 (T:ℝ), ContinuousAt g t → HasDerivAt v (g t) t) := by
  obtain ⟨N, modif, paths⟩ := process_ito D h
  have cn (t : ℝ) (ht : t ∈ Set.Icc 0 (T:ℝ)) : Integrable (N t) μ ∧ ∫ ω, N t ω ∂μ = 0 := by
    let u : ℝ≥0 := ⟨t,ht.1⟩
    have hu : u ≤ T := ht.2
    have e : N t =ᵐ[μ] localNoise (restrictTime D hu) h := modif u hu
    exact ⟨(center u hu).1.congr e.symm, (integral_congr_ae e).trans (center u hu).2⟩
  have eq := mean_balance D init (paths.mono fun _ hp => hp.2) cn hi
  have ig := hi.integral_prod_left
  refine ⟨eq, (FiniteIto.differentiate_mean T.coe_nonneg eq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr ig)).1, ?_⟩
  intro t ht cg
  have int := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
    (ig.mono_measure (Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right ht.2.le)))
  have meas : StronglyMeasurableAtFilter (fun s => ∫ ω, rate D H s ω ∂μ) (𝓝 t) volume :=
    ⟨_, Ioc_mem_nhds ht.1 ht.2, ig.aestronglyMeasurable⟩
  apply ((intervalIntegral.integral_hasDerivAt_right int meas cg).const_add
    (∫ ω, H (D.x ω) ∂μ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact eq r (Set.Ioo_subset_Icc_self hr)

section Spike
/-- A control applied only at time 1 has no effect on a Lebesgue drift integral. -/
def spike (t : ℝ≥0) : ℝ := if t = 1 then 1 else 0

theorem spike_zero (t : ℝ≥0) : spike =ᵐ[timeMeasureT t] (fun _ => 0) := by
  have avoid : ∀ᵐ s ∂leb, s ≠ 1 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact MathFin.ItoIntegralL2.timeMeasure_singleton _
  filter_upwards [ae_restrict_of_ae avoid] with s hs
  exact ite_eq_right hs

/-- Scalar deterministic special case of the diffusion, with F(x,u)=u. -/
def spikeModel (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Diffusion Unit Empty ℱ μ 2 where
  W := fun j => nomatch j
  law := fun j => nomatch j
  wc := fun j => nomatch j
  pair := fun j => nomatch j
  X := fun _ _ _ => 0
  x := fun _ _ => 0
  a := fun _ t _ => spike t
  b := fun _ j => nomatch j
  φ := fun _ _ j => nomatch j
  proc := fun _ => ⟨fun _ => measurable_const, measurable_const,
    ae_of_all _ fun _ => continuousOn_const⟩
  drift := ae_of_all _ fun _ _ => (integrable_zero _ _ _).congr (spike_zero 2).symm
  localize := ae_of_all _ fun _ => Eventually.of_forall fun _ => by
    refine ⟨fun _ j => Empty.elim j, fun _ t _ => ?_⟩
    have e : (∫ s in Set.Ioc 0 t, spike s ∂leb) = 0 :=
      (integral_congr_ae (spike_zero t)).trans (integral_zero _ _)
    simp [e]

def identityTest : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()

theorem spike_integrability (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let S := spikeModel ℱ μ
    Integrable (Function.uncurry (rate S identityTest))
      ((volume.restrict (Set.Ioc (0:ℝ) 2)).prod μ) ∧
    ∀ (t : ℝ≥0) (ht : t ≤ 2), localNoise (restrictTime S ht) (H := identityTest)
      identityTest.contDiff = fun _ => 0 := by
  constructor
  · apply (integrable_zero _ ℝ _).congr
    have avoid : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) 2), t ≠ 1 :=
      ae_restrict_of_ae (Measure.ae_ne _ _)
    have avoid' : ∀ᵐ p ∂(volume.restrict (Set.Ioc (0:ℝ) 2)).prod μ, p.1 ≠ 1 :=
      Measure.quasiMeasurePreserving_fst.ae avoid
    filter_upwards [avoid'] with p hp
    simp [Function.uncurry, rate, generator_eq, first, pd, identityTest, spikeModel, spike,
      Real.toNNReal_eq_one, hp]
  · intro t ht
    funext ω
    simp [localNoise, clippedNoise, stochastic]
    exact tendsto_const_nhds.limUnder_eq

/-- Even a smooth linear storage and bounded drift need not give the
pointwise generator identity at an isolated discontinuity. -/
theorem pointwise_failure (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let S := spikeModel ℱ μ
    ContDiff ℝ 2 identityTest ∧
    HasDerivAt (fun t => ∫ ω, value S identityTest t ω ∂μ) 0 1 ∧
    (∫ ω, rate S identityTest 1 ω ∂μ) = 1 ∧
    ¬ HasDerivAt (fun t => ∫ ω, value S identityTest t ω ∂μ)
      (∫ ω, rate S identityTest 1 ω ∂μ) 1 := by
  let S := spikeModel ℱ μ
  have der : HasDerivAt (fun t => ∫ ω, value S identityTest t ω ∂μ) 0 1 :=
    by simpa [value, state, S, spikeModel, identityTest] using (hasDerivAt_const (1:ℝ) (0:ℝ))
  have g : (∫ ω, rate S identityTest 1 ω ∂μ) = 1 := by
    simp [rate, generator_eq, first, pd, identityTest, S, spikeModel, spike]
  refine ⟨identityTest.contDiff, der, g, ?_⟩
  intro h
  exact zero_ne_one ((der.unique h).trans g)

end Spike
end TST.LocalIto
