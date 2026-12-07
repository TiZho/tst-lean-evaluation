module

public import TSTVectorBrownian
public import TST.Balance
public import MathFin.Probability.Brownian.ExitTime

@[expose] public section
noncomputable section
namespace TST.FiniteIto
open MeasureTheory ProbabilityTheory Filter Topology Finset MathFin.FilteredIto
open CommonIto CommonStopping CommonContinuous CommonProcessGeneral CommonPredictable CommonNoise
open scoped NNReal
variable {Ω I J : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {fil : Filtration ℝ≥0 m} [Fintype I] [DecidableEq I] [Fintype J]

private theorem integral_agrees_before_stop {W : ℝ≥0 → Ω → ℝ} (bm : IsFilteredPreBrownian W fil P)
    (cw : ∀ ω, Continuous (fun t => W t ω)) {T : ℝ≥0} {τ : Ω → ℝ≥0} (stop : IsStop fil τ)
    (u v : Lp ℝ 2 (trimMeasureT (μ := P) T fil)) (same : stopKernel T stop u = stopKernel T stop v) :
    ∀ᵐ ω ∂P, T ≤ τ ω → itoProcessCLM bm T T bm.measurable_eval u ω =
      itoProcessCLM bm T T bm.measurable_eval v ω := by
  filter_upwards [itoProcessCLM_stopKernel bm T T le_rfl bm.measurable_eval cw stop u,
    itoProcessCLM_stopKernel bm T T le_rfl bm.measurable_eval cw stop v,
    itoContinuousMod_modification bm T bm.measurable_eval cw u le_rfl,
    itoContinuousMod_modification bm T bm.measurable_eval cw v le_rfl] with ω hu hv eu ev h
  rw [same, hv, min_eq_left h] at hu
  exact eu.symm.trans (hu.symm.trans ev)

/-- Localization of compact Itô tests at the first exit of the state. The
untruncated gradient only needs to be square integrable on the given horizon. -/
theorem representsIto_of_cuts (T : ℝ≥0) (W : J → ℝ≥0 → Ω → ℝ)
    (law : ∀ j, IsFilteredPreBrownian (W j) fil P) (cw : ∀ j ω, Continuous (fun t => W j t ω))
    (Y : ℝ≥0 → Ω → I → ℝ) (ad : Adapted fil Y) (cy : ∀ ω, Continuous (fun t => Y t ω))
    (σ : I → J → ℝ) (H : (I → ℝ) → ℝ) (res : ((I → ℝ) → ℝ) → Ω → ℝ)
    (sqint : ∀ i j, MemLp (fun p : ℝ≥0 × Ω => pd H i (Y p.1 p.2) * σ i j) 2
      (trimMeasureT (μ := P) T fil))
    (cuts : ∀ n : ℕ, RepresentsIto fil P T W law σ Y (cut H n) T (res (cut H n)))
    (stable : ∀ ω, ∀ᶠ n : ℕ in atTop, res (cut H n) ω = res H ω) :
    RepresentsIto fil P T W law σ Y H T (res H) := by
  let G (i : I) (j : J) (p : ℝ≥0 × Ω) := pd H i (Y p.1 p.2) * σ i j
  let k i j := (sqint i j).toLp (G i j)
  refine ⟨k, fun i j => (sqint i j).coeFn_toLp, ?_⟩
  choose kn coeff repr using cuts
  let b (t : ℝ≥0) (ω : Ω) := ‖Y t ω‖
  have cb ω : Continuous (fun t => b t ω) := (cy ω).norm
  let exit (n : ℕ) := MathFin.exitTime b n
  let τ (n : ℕ) (ω : Ω) := (min (T : WithTop ℝ≥0) (exit n ω)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  have coeτ n ω : (τ n ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (exit n ω) :=
    WithTop.coe_untop ..
  have stop n : IsStop fil (τ n) := by
    intro t
    by_cases h : T ≤ t
    · have hτ ω : τ n ω ≤ t := by
        exact_mod_cast ((coeτ n ω).le.trans (min_le_left _ _)).trans (WithTop.coe_le_coe.mpr h)
      simp [hτ]
    · have same : {ω | τ n ω ≤ t} = {ω | exit n ω ≤ (t : WithTop ℝ≥0)} := by
        ext ω
        change τ n ω ≤ t ↔ _
        rw [← WithTop.coe_le_coe, coeτ, min_le_iff]
        exact or_iff_right (fun e => h (WithTop.coe_le_coe.mp e))
      rw [same]
      exact MathFin.isStoppingTime_exitTime_of_measurable (𝓕 := fil) (B := b) (fun u => continuous_norm.measurable.comp (ad u)) cb n t
  have stopped n i j : stopKernel T (stop n) (kn n i j) = stopKernel T (stop n) (k i j) := by
    apply Lp.ext
    filter_upwards [coeFn_stopKernel T (stop n) (kn n i j), coeFn_stopKernel T (stop n) (k i j),
      coeff n i j, (sqint i j).coeFn_toLp, ae_fst_mem_Ioc_trimMeasure_T (μ := P) T fil]
      with p hl hr hc hk ht
    rw [hl, hr, hc, hk, stopFactor_apply]
    split_ifs with h
    · have before : (p.1 : WithTop ℝ≥0) ≤ exit n p.2 :=
        (WithTop.coe_le_coe.mpr h).trans ((coeτ n p.2).le.trans (min_le_right _ _))
      have bound := MathFin.abs_le_N_of_le_exitTime cb ht.1 before
      simp only [b, abs_norm] at bound
      have near := cut_near (H := H) n (lt_of_le_of_lt bound (lt_add_one _))
      simp only [pd, near.fderiv_eq, one_mul]
    · simp
  have same n : ∀ᵐ ω ∂P, ∀ i j, T ≤ τ n ω →
      itoProcessCLM (law j) T T (law j).measurable_eval (kn n i j) ω =
        itoProcessCLM (law j) T T (law j).measurable_eval (k i j) ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      integral_agrees_before_stop (law j) (cw j) (stop n) _ _ (stopped n i j)
  filter_upwards [ae_all_iff.mpr repr, ae_all_iff.mpr same] with ω hrep hs
  have lim := MathFin.exitTime_tendsto_top cb ω
  rw [WithTop.tendsto_nhds_top_iff] at lim
  have escape := lim T
  obtain ⟨n, hn, he⟩ := ((stable ω).and escape).exists
  have full : T ≤ τ n ω := by
    rw [← WithTop.coe_le_coe, coeτ, min_eq_left he.le]
  rw [← hn, hrep n]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs n i j full

end TST.FiniteIto

namespace TST.FiniteIto
open MeasureTheory ProbabilityTheory Filter Topology Finset MathFin.FilteredIto
open CommonIto CommonProcessGeneral CommonPredictable CommonNoise
open scoped NNReal
variable {Ω I J : Type*} [m : MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype J]

omit m in
theorem additiveResidual_cut_stable (T : ℝ≥0) (Y : ℝ≥0 → Ω → I → ℝ) (y : Ω → I → ℝ)
    (a : I → ℝ≥0 → Ω → ℝ) (σ : I → J → ℝ) (H : (I → ℝ) → ℝ)
    (cy : ∀ ω, Continuous (fun t => Y t ω)) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, additiveResidual Y y a σ (cut H n) T ω = additiveResidual Y y a σ H T ω := by
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn ((cy ω).continuousOn (s := Set.Icc 0 T))).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (max r ‖y ω‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have large : max r ‖y ω‖ < (n : ℝ)+1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    linarith
  have near t (ht : t ∈ Set.Icc 0 T) : cut H n =ᶠ[𝓝 (Y t ω)] H :=
    cut_near n ((hr _ ⟨t, ht, rfl⟩).trans_lt ((le_max_left _ _).trans_lt large))
  have ini := cut_near (H := H) n ((le_max_right _ _).trans_lt large)
  unfold additiveResidual
  rw [(near T ⟨zero_le, le_rfl⟩).eq_of_nhds, ini.eq_of_nhds]
  congr 2
  · apply sum_congr rfl
    intro i _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [pd, (near t (Set.Ioc_subset_Icc_self ht)).fderiv_eq]
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [pd2, ((near t (Set.Ioc_subset_Icc_self ht)).fderiv (𝕜 := ℝ)).fderiv_eq]

/-- Every square-integrable Brownian integral in the representation is centered. -/
theorem RepresentsIto.centered {P : Measure Ω} [IsProbabilityMeasure P] {fil : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {W : J → ℝ≥0 → Ω → ℝ} {law : ∀ j, IsFilteredPreBrownian (W j) fil P}
    {σ : I → J → ℝ} {Y : ℝ≥0 → Ω → I → ℝ} {H : (I → ℝ) → ℝ} {res : Ω → ℝ}
    (repr : RepresentsIto fil P T W law σ Y H t res) : Integrable res P ∧ ∫ ω, res ω ∂P = 0 := by
  obtain ⟨k, _, eq⟩ := repr
  let M i j (u : ℝ≥0) := itoProcessCLM (law j) T u (law j).measurable_eval (k i j)
  have int i j : Integrable (M i j t : Ω → ℝ) P := (Lp.memLp _).integrable (by norm_num)
  have centered i j : ∫ ω, M i j t ω ∂P = 0 := by
    have ce := itoIntegralProcessGen_isMartingale (law j) T (law j).measurable_eval (k i j) (zero_le : 0 ≤ t)
    rw [← integral_condExp (fil.le 0), integral_congr_ae ce, itoProcessCLM_zero_time]
    simp
  refine ⟨(integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => int i j).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq]
  change (∫ ω, ∑ i, ∑ j, M i j t ω ∂P) = 0
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ fun j _ => int i j)]
  simp_rw [integral_finsetSum _ (fun j _ => int _ j), centered, sum_const_zero]

end TST.FiniteIto

namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open MathFin.FilteredIto.CommonNoise MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIto
open scoped NNReal Matrix.Norms.L2Operator MatrixOrder
variable {d : ℕ}

def potentialHessian (H : Space d → ℝ) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => partialD i (partialD j H) x

def itoCorrection (R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) (x : Space d) :=
  (R * potentialHessian H x).trace

def dissipatedPower (R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) (x : Space d) :=
  let τ := (gradient H x).ofLp
  τ ⬝ᵥ (R *ᵥ τ)

/-- The skew interconnection does no work. The signed Hessian correction is
the trace of R times the Hessian, at the actual state. -/
theorem potential_generator (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    (H : Space d → ℝ) (x : Space d) :
    langevinGenerator J R H H x = itoCorrection R H x - dissipatedPower R H x := by
  let τ := (gradient H x).ofLp
  have zero : τ ⬝ᵥ (J *ᵥ τ) = 0 := by
    have e := dotProduct_transpose_mulVec J τ τ
    rw [skew, neg_mulVec, dotProduct_neg] at e
    linarith
  have separate : langevinGenerator J R H H x = τ ⬝ᵥ ((J-R) *ᵥ τ) + itoCorrection R H x := by
    simp only [langevinGenerator, dotProduct, mulVec, mul_sum, itoCorrection, trace, Matrix.diag, Matrix.mul_apply,
      potentialHessian, τ, gradient_coordinate, Matrix.sub_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [separate, sub_mulVec, dotProduct_sub, zero]
  change 0 - τ ⬝ᵥ (R *ᵥ τ) + _ = _ - τ ⬝ᵥ (R *ᵥ τ)
  ring

theorem dissipatedPower_nonneg {R : Matrix (Fin d) (Fin d) ℝ} (pos : R.PosSemidef)
    (H : Space d → ℝ) (x : Space d) : 0 ≤ dissipatedPower R H x := by
  simpa [dissipatedPower] using pos.dotProduct_mulVec_nonneg (gradient H x).ofLp

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Brownian part of the energy increment, after subtracting the finite-variation part. -/
def potentialNoise (J R S : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) :=
  coordinateResidual (matrixDrift J R H) S X ξ (H ∘ WithLp.toLp 2)

/-- Almost-sure Itô balance together with the Brownian integral representation
and centering of its noise for a possibly random initial state. -/
theorem potential_ito (fil : Filtration ℝ≥0 m) (J R S : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} (hf : ContDiff ℝ 2 H) (cg : Continuous (gradient H))
    (W : ℝ≥0 → Ω → Space d) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j → IndependentPair fil (fun s ω => W s ω i) (fun s ω => W s ω j) P)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (ax : Adapted fil (fun t ω => X ω (t : ℝ))) (sol : SolvesLangevin W J R S H ξ X) (t : ℝ≥0)
    (sqint : ∀ i j, MemLp (fun p : ℝ≥0 × Ω => gradient H (X p.2 (p.1 : ℝ)) i * S i j) 2
      (trimMeasureT (μ := P) t fil)) :
    let N := potentialNoise J R S H X ξ t
    (∀ ω, H (X ω t) = H (ξ ω) +
      (∫ s in 0..(t : ℝ), itoCorrection R H (X ω s) - dissipatedPower R H (X ω s)) + N ω) ∧
    FiniteIto.RepresentsIto fil P t (fun j u ω => W u ω j) bm S
      (fun u ω => (X ω (u : ℝ)).ofLp) (H ∘ WithLp.toLp 2) t N ∧ Integrable N P ∧ ∫ ω, N ω ∂P = 0 := by
  intro N
  let Y (u : ℝ≥0) (ω : Ω) := (X ω (u : ℝ)).ofLp
  let g := H ∘ (euclideanCoords d)
  let res := fun f => coordinateResidual (matrixDrift J R H) S X ξ f t
  have cy ω : Continuous (fun u => Y u ω) := (euclideanCoords d).symm.continuous.comp
    ((X ω).continuous.comp NNReal.continuous_coe)
  have hg : ContDiff ℝ 2 g := hf.comp (euclideanCoords d).contDiff
  have repr : FiniteIto.RepresentsIto fil P t (fun j u ω => W u ω j) bm S Y g t N := by
    apply FiniteIto.representsIto_of_cuts t _ bm
      (fun j ω => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j).continuous.comp (cw ω)) Y
      (fun u => (euclideanCoords d).symm.continuous.measurable.comp (ax u)) cy S g res
    · intro i j
      have e (p : ℝ≥0 × Ω) : pd g i (Y p.1 p.2) = gradient H (X p.2 (p.1 : ℝ)) i :=
        (pd_coords (hf.differentiable (by norm_num)) i _).trans (gradient_coordinate H _ i).symm
      simpa only [e] using sqint i j
    · intro n
      exact (coordinate_ito_of_dynamics fil ((toEuclideanCLM (𝕜 := ℝ) (J-R)).continuous.comp cg)
        S ξ init W cw w₀ bm pair X ax sol (FiniteIto.cut g n) (hg.mul (FiniteIto.bump n).contDiff)
        ((FiniteIto.bump n).hasCompactSupport.mul_left) 0 t (zero_le : 0 ≤ t)).2
    · exact FiniteIto.additiveResidual_cut_stable t Y _ _ S g cy
  refine ⟨fun ω => ?_, repr, repr.centered⟩
  have e := coordinate_residual_eq J R S cov cg hf X ξ t ω
  simp only [compensated, Real.toNNReal_coe, potential_generator J R skew] at e
  have clock : (∫ s in 0..(t : ℝ), itoCorrection R H (X ω (s.toNNReal : ℝ)) -
      dissipatedPower R H (X ω (s.toNNReal : ℝ))) =
      ∫ s in 0..(t : ℝ), itoCorrection R H (X ω s) - dissipatedPower R H (X ω s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    simp only [Real.coe_toNNReal s hs.1]
  change _ = _ + _ + coordinateResidual _ _ _ _ _ _ _
  rw [e, clock]
  ring

open MathFin.FilteredIto.CommonProcessGeneral in
/-- The canonical square-root realization of 16.4, with one stochastic
integral per Brownian coordinate and integrand (√(2R))ᵀ ∇H. -/
theorem potential_sqrt_ito (fil : Filtration ℝ≥0 m) (J R : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) (pos : R.PosSemidef)
    {H : Space d → ℝ} (hf : ContDiff ℝ 2 H) (cg : Continuous (gradient H))
    (W : ℝ≥0 → Ω → Space d) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j → IndependentPair fil (fun s ω => W s ω i) (fun s ω => W s ω j) P)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (ax : Adapted fil (fun t ω => X ω (t : ℝ))) (t : ℝ≥0) :
    let S := CFC.sqrt ((2 : ℝ) • R)
    SolvesLangevin W J R S H ξ X →
    (∀ i j, MemLp (fun p : ℝ≥0 × Ω => gradient H (X p.2 (p.1 : ℝ)) i * S i j) 2
      (trimMeasureT (μ := P) t fil)) →
    ∃ k : Fin d → Lp ℝ 2 (trimMeasureT (μ := P) t fil),
      (∀ j, ⇑(k j) =ᵐ[trimMeasureT (μ := P) t fil] fun p =>
        (S.transpose *ᵥ (gradient H (X p.2 (p.1 : ℝ))).ofLp) j) ∧
      ∀ᵐ ω ∂P, H (X ω t) = H (ξ ω) +
        (∫ s in 0..(t : ℝ), itoCorrection R H (X ω s) - dissipatedPower R H (X ω s)) +
        ∑ j, itoProcessCLM (bm j) t t (bm j).measurable_eval (k j) ω := by
  intro S sol sqint
  obtain ⟨energy, ⟨k, coeff, repr⟩, _⟩ :=
    potential_ito fil J R S skew (sqrt_noise_covariance pos) hf cg W cw w₀ bm pair X ξ init ax sol t sqint
  refine ⟨fun j => ∑ i, k i j, ?_, ?_⟩
  · intro j
    filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => k i j),
      ae_all_iff.mpr (fun i => coeff i j)] with p total values
    rw [total]
    apply sum_congr rfl
    intro i _
    rw [values i]
    have deriv := pd_coords (hf.differentiable (by norm_num)) i (X p.2 (p.1 : ℝ))
    change pd (H ∘ euclideanCoords d) i _ * S i j = S i j * gradient H _ i
    rw [deriv, gradient_coordinate, mul_comm]
    rfl
  · have summed (j : Fin d) :
        ∀ᵐ ω ∂P, itoProcessCLM (bm j) t t (bm j).measurable_eval (∑ i, k i j) ω =
          ∑ i, itoProcessCLM (bm j) t t (bm j).measurable_eval (k i j) ω := by
      rw [map_sum]
      exact Lp.coeFn_fun_finsetSum _ _
    filter_upwards [repr, ae_all_iff.mpr summed] with ω noise sums
    rw [energy ω, noise, sum_comm]
    simp only [sums]

end TST.Langevin

namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Set Filter Matrix
open MathFin.FilteredIto.CommonNoise MathFin.FilteredIto.CommonPredictable
open scoped NNReal Matrix.Norms.L2Operator MatrixOrder
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

def meanPotential (P : Measure Ω) (H : Space d → ℝ) (X : Ω → C(ℝ, Space d)) (t : ℝ) :=
  ∫ ω, H (X ω t) ∂P

def meanInput (P : Measure Ω) (R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    (X : Ω → C(ℝ, Space d)) (t : ℝ) :=
  ∫ ω, max (itoCorrection R H (X ω t)) 0 ∂P

def meanResolution (P : Measure Ω) (R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    (X : Ω → C(ℝ, Space d)) (t : ℝ) :=
  (∫ ω, dissipatedPower R H (X ω t) ∂P) + ∫ ω, max (-itoCorrection R H (X ω t)) 0 ∂P

/-- Mean potential and nonnegative rates on a finite horizon. -/
structure MeanFluxBalance (T : ℝ) (energy input resolved : ℝ → ℝ) : Prop where
  input_nonneg : ∀ t, 0 ≤ input t
  resolved_nonneg : ∀ t, 0 ≤ resolved t
  input_integrable : IntervalIntegrable input volume 0 T
  resolved_integrable : IntervalIntegrable resolved volume 0 T
  evolution : ∀ t ∈ Icc 0 T, energy t = energy 0 + ∫ s in 0..t, input s - resolved s

theorem MeanFluxBalance.derivative {T : ℝ} {e i r : ℝ → ℝ} (bal : MeanFluxBalance T e i r)
    (hT : 0 ≤ T) :
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T → HasDerivAt e (i t - r t) t) ∧
    (Continuous (fun t => i t - r t) → ∀ t ∈ Ioo 0 T, HasDerivAt e (i t - r t) t) :=
  FiniteIto.differentiate_mean hT bal.evolution (bal.input_integrable.sub bal.resolved_integrable)

/-- A01 on any subinterval, with the same integrated rates as the differential law. -/
def MeanFluxBalance.window {T : ℝ} {e i r : ℝ → ℝ} (bal : MeanFluxBalance T e i r)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : Balance.Window where
  input := ∫ s in a..b, i s
  resolved := ∫ s in a..b, r s
  delta := e b - e a
  input_nonneg := intervalIntegral.integral_nonneg hab fun s _ => bal.input_nonneg s
  resolved_nonneg := intervalIntegral.integral_nonneg hab fun s _ => bal.resolved_nonneg s
  balance := by
    have sub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) {u v : ℝ}
        (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) : IntervalIntegrable f volume u v := by
      apply hf.mono_set
      rw [uIcc_of_le huv, uIcc_of_le ((hu.trans huv).trans hv)]
      exact Icc_subset_Icc hu hv
    have split := intervalIntegral.integral_add_adjacent_intervals
      (sub (bal.input_integrable.sub bal.resolved_integrable) le_rfl ha (hab.trans hb))
      (sub (bal.input_integrable.sub bal.resolved_integrable) ha hab hb)
    rw [intervalIntegral.integral_sub (sub bal.input_integrable ha hab hb)
      (sub bal.resolved_integrable ha hab hb)] at split
    linarith [bal.evolution a ⟨ha,hab.trans hb⟩, bal.evolution b ⟨ha.trans hab,hb⟩]

theorem MeanFluxBalance.ratio {T : ℝ} {e i r : ℝ → ℝ} (bal : MeanFluxBalance T e i r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (pos : 0 < ∫ s in a..b, r s) :
    let α := (∫ s in a..b, i s) / (∫ s in a..b, r s)
    e b - e a = (α - 1) * (∫ s in a..b, r s) ∧ (e b = e a → α = 1) := by
  let w := bal.window a b ha hab hb
  exact ⟨Balance.accumulation w pos, fun equal => (Balance.accumulation_signs w pos).2.1.mpr (sub_eq_zero.mpr equal)⟩

private theorem mean_signed_balance {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    (A D E : ℝ → Ω → ℝ) (E₀ : Ω → ℝ) (N : ℝ≥0 → Ω → ℝ)
    (iE : Integrable E₀ P) (iA : Integrable (Function.uncurry A) ((volume.restrict (Ioc 0 (T:ℝ))).prod P))
    (iD : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 (T:ℝ))).prod P))
    (nn : ∀ t ω, 0 ≤ D t ω)
    (ito : ∀ t ≤ T, (∀ ω, E t ω = E₀ ω + (∫ s in 0..(t:ℝ), A s ω - D s ω) + N t ω) ∧
      Integrable (N t) P ∧ ∫ ω, N t ω ∂P = 0) :
    MeanFluxBalance T (fun t => ∫ ω, E t ω ∂P) (fun t => ∫ ω, max (A t ω) 0 ∂P)
      (fun t => (∫ ω, D t ω ∂P) + ∫ ω, max (-A t ω) 0 ∂P) := by
  let i (t : ℝ) := ∫ ω, max (A t ω) 0 ∂P
  let r (t : ℝ) := (∫ ω, D t ω ∂P) + ∫ ω, max (-A t ω) 0 ∂P
  have mean (t : ℝ≥0) (ht : t ≤ T) : (∫ ω, E t ω ∂P) = (∫ ω, E₀ ω ∂P) + ∫ s in 0..(t:ℝ), i s - r s := by
    let timeMeasure := volume.restrict (Ioc 0 (t : ℝ))
    have small : timeMeasure.prod P ≤ (volume.restrict (Ioc 0 (T:ℝ))).prod P :=
      Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (show (t : ℝ) ≤ T from ht))) le_rfl
    have ia := iA.mono_measure small
    have idis := iD.mono_measure small
    have net : Integrable (fun p : ℝ × Ω => A p.1 p.2 - D p.1 p.2) (timeMeasure.prod P) := ia.sub idis
    obtain ⟨path, iN, zero⟩ := ito t ht
    have eq (ω) : E t ω = E₀ ω + (∫ s, A s ω - D s ω ∂timeMeasure) + N t ω := by
      rw [path, intervalIntegral.integral_of_le t.coe_nonneg]
    have driftInt : Integrable (fun ω => ∫ s, A s ω - D s ω ∂timeMeasure) P := net.integral_prod_right
    have sumInt : Integrable (fun ω => E₀ ω + ∫ s, A s ω - D s ω ∂timeMeasure) P := iE.add driftInt
    simp_rw [eq]
    rw [integral_add sumInt iN, zero, add_zero, integral_add iE driftInt, ← integral_integral_swap net,
      intervalIntegral.integral_of_le t.coe_nonneg]
    congr 1
    apply integral_congr_ae
    filter_upwards [ia.prod_right_ae, idis.prod_right_ae] with s hA hD
    change Integrable (A s) P at hA
    change Integrable (D s) P at hD
    have negative : Integrable (fun ω => max (-A s ω) 0) P := hA.neg.pos_part
    have point (ω) : A s ω = max (A s ω) 0 - max (-A s ω) 0 := by
      rcases le_total 0 (A s ω) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have split : (∫ ω, A s ω ∂P) = (∫ ω, max (A s ω) 0 ∂P) - ∫ ω, max (-A s ω) 0 ∂P := by
      rw [← integral_sub hA.pos_part negative]
      exact integral_congr_ae (ae_of_all _ point)
    dsimp only [i,r]
    rw [integral_sub hA hD, split]
    ring
  refine ⟨fun _ => integral_nonneg fun _ => le_max_right _ _, fun t =>
    add_nonneg (integral_nonneg (nn t)) (integral_nonneg fun _ => le_max_right _ _),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr iA.pos_part.integral_prod_left,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr
      (iD.integral_prod_left.add iA.neg.pos_part.integral_prod_left), ?_⟩
  intro t ht
  have start := mean 0 (zero_le : 0 ≤ T)
  simp at start
  simpa only [Real.coe_toNNReal t ht.1, ← start] using mean t.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr ht.2)

end TST.Langevin

namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Set Matrix
open MathFin.FilteredIto.CommonNoise MathFin.FilteredIto.CommonPredictable
open scoped NNReal Matrix.Norms.L2Operator MatrixOrder
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Proposition 16.4. The solution with noise covariance 2R has nonnegative
mean input and resolution rates. Square integrability of the Brownian
integrand implies centering, including for a random initial condition. -/
theorem potential_mean_balance (fil : Filtration ℝ≥0 m) (J R S : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) (pos : R.PosSemidef) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} (hf : ContDiff ℝ 2 H) (cg : Continuous (gradient H))
    (W : ℝ≥0 → Ω → Space d) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j → IndependentPair fil (fun s ω => W s ω i) (fun s ω => W s ω j) P)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (ax : Adapted fil (fun t ω => X ω (t : ℝ))) (sol : SolvesLangevin W J R S H ξ X) (T : ℝ≥0)
    (sqint : ∀ i j, MemLp (fun p : ℝ≥0 × Ω => gradient H (X p.2 (p.1 : ℝ)) i * S i j) 2
      (trimMeasureT (μ := P) T fil))
    (initial : Integrable (fun ω => H (ξ ω)) P)
    (traceInt : Integrable (fun p : ℝ × Ω => itoCorrection R H (X p.2 p.1)) ((volume.restrict (Ioc 0 (T:ℝ))).prod P))
    (powerInt : Integrable (fun p : ℝ × Ω => dissipatedPower R H (X p.2 p.1)) ((volume.restrict (Ioc 0 (T:ℝ))).prod P)) :
    MeanFluxBalance T (meanPotential P H X) (meanInput P R H X) (meanResolution P R H X) := by
  apply mean_signed_balance (fun s ω => itoCorrection R H (X ω s))
    (fun s ω => dissipatedPower R H (X ω s)) (fun s ω => H (X ω s)) (fun ω => H (ξ ω))
    (potentialNoise J R S H X ξ) initial traceInt powerInt (fun _ _ => dissipatedPower_nonneg pos H _)
  intro t ht
  have bal := potential_ito fil J R S skew cov hf cg W cw w₀ bm pair X ξ init ax sol t
    (fun i j => (sqint i j).mono_measure (MathFin.FilteredIto.CommonHorizon.trimMeasure_T_mono ht))
  exact ⟨bal.1, bal.2.2⟩

omit [IsProbabilityMeasure P] in
/-- Equality of the endpoint laws implies a unit integrated ratio whenever the
integrated resolution is positive. In particular this applies to Gibbs stationarity. -/
theorem stationary_potential_ratio (H : Space d → ℝ) (hH : Continuous H) (X : Ω → C(ℝ, Space d))
    {R : Matrix (Fin d) (Fin d) ℝ} {T : ℝ≥0}
    (bal : MeanFluxBalance T (meanPotential P H X) (meanInput P R H X) (meanResolution P R H X))
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T)
    (ma : Measurable (fun ω => X ω (a : ℝ))) (mb : Measurable (fun ω => X ω (b : ℝ)))
    (law : P.map (fun ω => X ω (b : ℝ)) = P.map (fun ω => X ω (a : ℝ)))
    (pos : 0 < ∫ s in (a:ℝ)..(b:ℝ), meanResolution P R H X s) :
    (∫ s in (a:ℝ)..(b:ℝ), meanInput P R H X s) / (∫ s in (a:ℝ)..(b:ℝ), meanResolution P R H X s) = 1 := by
  apply (bal.ratio a.coe_nonneg (show (a:ℝ) ≤ b from hab) (show (b:ℝ) ≤ T from hb) pos).2
  unfold meanPotential
  rw [← integral_map mb.aemeasurable hH.aestronglyMeasurable, law,
    integral_map ma.aemeasurable hH.aestronglyMeasurable]

end TST.Langevin

namespace TST.Langevin
open GaussianModel Matrix
open scoped Matrix.Norms.L2Operator

/-- At the origin, the confining smooth potential x²/2 + 2 cos(x) has a
negative Itô correction for unit mobility. -/
theorem negative_correction_example :
    let H := fun x : Space 1 => (x 0)^2 / 2 + 2 * Real.cos (x 0)
    itoCorrection (1 : Matrix (Fin 1) (Fin 1) ℝ) H 0 = -1 := by
  intro H
  let p : Space 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have unit : p (coord 0) = 1 := by simp [p, coord]
  have first : partialD 0 H = fun x => p x - 2 * Real.sin (p x) := by
    funext x
    have d := (((p.hasFDerivAt (x := x)).pow 2).mul_const (2:ℝ)⁻¹).add
      (((Real.hasDerivAt_cos (p x)).comp_hasFDerivAt x p.hasFDerivAt).const_mul 2)
    change fderiv ℝ (fun y => (p y)^2 / 2 + 2 * Real.cos (p y)) x (coord 0) = _
    simp only [div_eq_mul_inv]
    have der := d.fderiv
    simp only [Pi.add_def, Function.comp_def] at der
    rw [der]
    simp [unit]
    ring
  have d2 := (p.hasFDerivAt (x := (0 : Space 1))).sub
    (((Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt 0 p.hasFDerivAt).const_mul 2)
  change (1 * potentialHessian H 0).trace = _
  simp only [one_mul, trace, Fin.sum_univ_one, diag_apply, potentialHessian, first]
  unfold partialD
  have der := d2.fderiv
  simp only [Pi.sub_def, Function.comp_def] at der
  rw [der]
  norm_num [unit]

end TST.Langevin
