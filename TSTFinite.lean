module
public import TSTIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Extension de la formule de Granville Gu (MathFin, Apache 2.0).
Les estimations bilinéaires sont appliquées séparément à chaque paire de bruits. -/
@[expose] public section
noncomputable section
namespace TST.FiniteIto
open MeasureTheory ProbabilityTheory Filter Topology Finset MathFin.FilteredIto
open CommonIto CommonNoise CommonL2 CommonPredictable CommonIntegral CommonProcess
  CommonProcessGeneral CommonContinuous CommonLocality CommonStopping CommonRiemann CommonCovariation
open MathFin (unifPart)
open scoped NNReal
local notation "leb" => MathFin.ItoIntegralL2.timeMeasure
variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

structure Diffusion (I J : Type*) [Fintype J] (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ≥0) where
  W : J → ℝ≥0 → Ω → ℝ
  law : ∀ j, IsFilteredPreBrownian (W j) ℱ μ
  wc : ∀ j ω, Continuous fun t => W j t ω
  pair : ∀ j l, j ≠ l → IndependentPair ℱ (W j) (W l) μ
  X : I → ℝ≥0 → Ω → ℝ
  x : I → ℝ
  a : I → ℝ≥0 → Ω → ℝ
  b : I → J → ℝ≥0 → Ω → ℝ
  φ : I → J → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)
  proc : ∀ i, ContProcess ℱ μ T (X i)
  drift : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (fun t => a i t ω) (Set.Icc 0 T)
  diff : ∀ i j, ContProcess ℱ μ T (b i j)
  ker : ∀ i j, ⇑(φ i j) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun p => b i j p.1 p.2
  eq : ∀ᵐ ω ∂μ, ∀ i, ∀ t ≤ T, X i t ω = x i + ∫ s in Set.Ioc 0 t, a i s ω ∂leb
    + ∑ j, itoContinuousMod T (law j).measurable_eval (φ i j) t ω

variable [Fintype J] (D : Diffusion I J ℱ μ T)
def M (i : I) (j : J) (ω : Ω) (t : ℝ≥0) :=
  itoContinuousMod T (D.law j).measurable_eval (D.φ i j) t ω

private def Vanishes (μ : Measure Ω) (e : ℕ → Ω → ℝ) :=
  (∀ n, Integrable (e n) μ) ∧ Tendsto (fun n => ∫ ω, |e n ω| ∂μ) atTop (𝓝 0)

variable {w : ℝ≥0 → Ω → ℝ} {C : ℝ}
def noise (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) (ω : Ω) :=
  itoIntegralCLMT (D.law j) T (mulKernel T hw.pred hw.bdd (D.φ i j)) ω

private def rs (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) (n : ℕ) (ω : Ω) :=
  (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (M D i j ω)) - noise D hw i j ω

private theorem rs_ok (hw : GoodProcess ℱ μ T w C) (i : I) (j : J) :
    Vanishes μ (rs D hw i j) := by
  have h (n) : MemLp (rs D hw i j n) 2 μ :=
    (memLp_rs (D.law j) (D.wc j) T n hw (D.φ i j)).sub (Lp.memLp _)
  refine ⟨fun n => (h n).integrable (by norm_num), squeeze_zero
    (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n =>
      MathFin.integral_abs_le_sqrt_integral_sq (h n)) ?_⟩
  have e := tendsto_riemannStieltjes (D.law j) T (D.law j).measurable_eval (D.wc j)
    hw.adapted hw.pred hw.bdd hw.cont (D.φ i j)
  simpa only [Real.sqrt_zero, rs, noise, M, gridIncr] using e.sqrt

variable [DecidableEq J]
def cov (w : ℝ≥0 → Ω → ℝ) (i k : I) (j : J) (ω : Ω) :=
  ∫ s in Set.Ioc 0 T, w s ω * D.b i j s ω * D.b k j s ω ∂leb

private def qe (w : ℝ≥0 → Ω → ℝ) (i k : I) (j l : J) (n : ℕ) (ω : Ω) :=
  (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (M D i j ω)
    * gridIncr T n p (M D k l ω)) - (if j = l then cov D w i k j ω else 0)

private theorem qe_ok (hw : GoodProcess ℱ μ T w C) (i k : I) (j l : J) :
    Vanishes μ (qe D w i k j l) := by
  have hi := fun n => integrable_frozenBilinear (D.law j) (D.wc j) (D.law l) (D.wc l)
    T n (fun t => (hw.adapted t).mono (ℱ.le t) le_rfl) hw.bdd (D.φ i j) (D.φ k l)
  unfold Vanishes qe
  by_cases e : j = l
  · subst l
    simp only [ite_true]
    exact ⟨fun n => (hi n).sub (integrable_timeIntegral_mul T hw (D.ker i j) (D.ker k j)),
      tendsto_covariation_same_L2 (D.law j) (D.wc j) T hw (D.diff i j) (D.diff k j)
        (D.ker i j) (D.ker k j)⟩
  · simp only [ite_eq_right e, sub_zero]
    exact ⟨hi, tendsto_covariation_cross_L2 (D.pair j l e) (D.wc j) (D.wc l) T hw
      (D.diff i j) (D.diff k l) (D.ker i j) (D.ker k l)⟩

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

def total (i : I) (ω : Ω) (t : ℝ≥0) := ∑ j, M D i j ω t

omit [DecidableEq J] in
private theorem rs_sum (hw : GoodProcess ℱ μ T w C) (i : I) (n : ℕ) (ω : Ω) :
    ∑ j, rs D hw i j n ω =
      (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (total D i ω)) -
        ∑ j, noise D hw i j ω := by
  simp only [rs, sum_sub_distrib]
  rw [sum_comm]
  simp only [gridIncr, total, ← sum_sub_distrib, mul_sum]

private theorem qe_sum (w : ℝ≥0 → Ω → ℝ) (i k : I) (n : ℕ) (ω : Ω) :
    ∑ j, ∑ l, qe D w i k j l n ω =
      (∑ p ∈ range n, w (unifPart T n p) ω * gridIncr T n p (total D i ω)
        * gridIncr T n p (total D k ω)) - ∑ j, cov D w i k j ω := by
  simp only [qe, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  simp_rw [sum_comm (s := univ) (t := range n)]
  simp only [gridIncr, total, ← sum_sub_distrib, ← mul_sum, ← sum_mul]

variable [Fintype I] [DecidableEq I]
abbrev state (t : ℝ≥0) (ω : Ω) (i : I) := D.X i t ω
def first (H : (I → ℝ) → ℝ) (i : I) (t : ℝ≥0) (ω : Ω) := pd H i (state D t ω)
def second (H : (I → ℝ) → ℝ) (i k : I) (t : ℝ≥0) (ω : Ω) := pd2 H i k (state D t ω)
def compensator (H : (I → ℝ) → ℝ) (ω : Ω) :=
  (∑ i, ∫ s in Set.Ioc 0 T, first D H i s ω * D.a i s ω ∂leb) +
    (1 / 2) * ∑ i, ∑ k, ∑ j, cov D (second D H i k) i k j ω

variable {H : (I → ℝ) → ℝ} {A B : ℝ}
def stochastic (hf : ItoTest H A B) (ω : Ω) :=
  ∑ i, ∑ j, noise D (goodProcess_pd D.proc hf i) i j ω

theorem finite_bounded (hf : ItoTest H A B) :
    ∀ᵐ ω ∂μ, H (state D T ω) = H D.x + compensator D H ω + stochastic D hf ω := by
  let E : I ⊕ (I × I) ⊕ I → ℕ → Ω → ℝ := Sum.elim
    (fun i n ω => ∑ j, rs D (goodProcess_pd D.proc hf i) i j n ω)
    (Sum.elim (fun ik n ω => ∑ j, ∑ l, qe D (second D H ik.1 ik.2) ik.1 ik.2 j l n ω)
      (fun i n ω => ∑ j, ∑ l, qe D (fun _ _ => 1) i i j l n ω))
  have he : ∀ k, Vanishes μ (E k) := by
    rintro (i | ik | i)
    · exact sum_ok fun j => rs_ok D (goodProcess_pd D.proc hf i) i j
    · exact sum_ok fun j => sum_ok fun l =>
        qe_ok D (goodProcess_pd2 D.proc hf ik.1 ik.2) ik.1 ik.2 j l
    · exact sum_ok fun j => sum_ok fun l => qe_ok D (goodProcess_one T) i i j l
  obtain ⟨ns, hn, hae⟩ := exists_subseq_ae_of_integral_abs_fintype
    (fun k => (he k).1) (fun k => (he k).2)
  have hc : ∀ᵐ ω ∂μ, ∀ i j, ContinuousOn (M D i j ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      itoContinuousMod_continuousOn (D.law j) T (D.law j).measurable_eval (D.wc j) (D.φ i j)
  have hz : ∀ᵐ ω ∂μ, ∀ i j, M D i j ω 0 = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      itoContinuousMod_zero_ae (D.law j) T (D.wc j) (D.φ i j)
  filter_upwards [D.eq, D.drift, hc, hz, ae_all_iff.mpr (fun i => (D.proc i).cont), hae]
    with ω eq ha cont zero xc lim
  have key := ito_assembly hf (y := D.x) (Y := fun t => state D t ω)
    (MB := fun i => total D i ω) (MZ := fun _ _ => 0) (a := fun i s => D.a i s ω)
    (IR := fun i => ∑ j, noise D (goodProcess_pd D.proc hf i) i j ω)
    (LQ := fun i k => ∑ j, cov D (second D H i k) i k j ω)
    (LQ1 := fun i => ∑ j, cov D (fun _ _ => 1) i i j ω)
    (fun i t ht => by rw [add_zero]; exact eq i t ht) ha
    (fun i => continuousOn_finsetSum _ fun j _ => cont i j) (fun _ => continuousOn_const)
    xc (fun i => sum_eq_zero fun j _ => zero i j) (fun _ => rfl) hn
    (by
      intro i
      have h := lim (Sum.inl i)
      simp only [E, Sum.elim_inl, rs_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul, second, state] using h)
    (by
      intro i k
      have h := lim (Sum.inr (Sum.inl (i,k)))
      simp only [E, Sum.elim_inl, Sum.elim_inr, qe_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul, second, state] using h)
    (by
      intro i
      have h := lim (Sum.inr (Sum.inr i))
      simp only [E, Sum.elim_inr, qe_sum] at h
      apply tendsto_sub_nhds_zero_iff.mp
      simpa only [gridIncr, sub_self, add_zero, one_mul, second, state] using h)
  unfold compensator stochastic first
  rw [key]
  ring

def bump (n : ℕ) : ContDiffBump (0 : I → ℝ) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

def cut (H : (I → ℝ) → ℝ) (n : ℕ) := fun x => H x * (bump (I := I) n) x

omit [DecidableEq I] in
theorem cut_test (hH : ContDiff ℝ 2 H) (n : ℕ) : ∃ a b, ItoTest (cut H n) a b := by
  let _ : NormedAddCommGroup ((I → ℝ) →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ ((I → ℝ) →L[ℝ] ℝ) := inferInstance
  have h : ContDiff ℝ 2 (cut H n) := hH.mul (bump (I := I) n).contDiff
  have hc : HasCompactSupport (cut H n) := (bump (I := I) n).hasCompactSupport.mul_left
  have d : ContDiff ℝ 1 (fderiv ℝ (cut H n)) := h.fderiv_right (by norm_num)
  have q := d.continuous_fderiv (by norm_num)
  have k := hc.fderiv ℝ
  have l := k.fderiv ℝ
  obtain ⟨a, ha⟩ := (k.isCompact_range d.continuous).isBounded.exists_norm_le
  obtain ⟨b, hb⟩ := (l.isCompact_range q).isBounded.exists_norm_le
  refine ⟨a,b,h,fun x => ha _ ⟨x,rfl⟩,fun x => hb _ ⟨x,rfl⟩,?_⟩
  simpa only [dist_eq_norm] using Metric.uniformContinuous_iff.mp (l.uniformContinuous_of_continuous q)

omit [DecidableEq I] in
theorem cut_near (n : ℕ) {x : I → ℝ} (hx : ‖x‖ < (n:ℝ)+1) :
    cut H n =ᶠ[𝓝 x] H := by
  have hb : x ∈ Metric.ball 0 (bump (I := I) n).rIn := by simpa [bump] using hx
  filter_upwards [(bump (I := I) n).eventuallyEq_one_of_mem_ball hb] with y hy
  simp [cut, hy]

def clippedNoise (h : ContDiff ℝ 2 H) (n : ℕ) :=
  stochastic D (cut_test h n).choose_spec.choose_spec

/-- Limite des intégrales d'Itô des gradients tronqués, à horizon fixé. -/
def localNoise (h : ContDiff ℝ 2 H) (ω : Ω) :=
  limUnder atTop (fun n => clippedNoise D h n ω)

theorem stabilizes (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      clippedNoise D h n ω = H (state D T ω) - H D.x - compensator D H ω := by
  have allcuts := ae_all_iff.mpr (fun n => finite_bounded D (cut_test h n).choose_spec.choose_spec)
  filter_upwards [allcuts, ae_all_iff.mpr (fun i => (D.proc i).cont)] with ω hall hc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr hc
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn cv).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (max r ‖D.x‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have bound : max r ‖D.x‖ < (n:ℝ)+1 := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have near (t) (ht : t ∈ Set.Icc 0 T) : cut H n =ᶠ[𝓝 (state D t ω)] H :=
    cut_near n ((hr _ ⟨t, ht, rfl⟩).trans_lt ((le_max_left _ _).trans_lt bound))
  have init := cut_near (H := H) n ((le_max_right _ _).trans_lt bound)
  have ce : compensator D (cut H n) ω = compensator D H ω := by
    unfold compensator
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
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [second, pd2]
      rw [((near t (Set.Ioc_subset_Icc_self ht)).fderiv (𝕜 := ℝ)).fderiv_eq]
  have e := hall n
  rw [(near T ⟨zero_le,le_rfl⟩).eq_of_nhds, init.eq_of_nhds, ce] at e
  unfold clippedNoise
  linarith

theorem finite_ito (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, H (state D T ω) = H D.x + compensator D H ω + localNoise D h ω := by
  filter_upwards [stabilizes D h] with ω he
  have ht : Tendsto (fun n => clippedNoise D h n ω) atTop
      (𝓝 (H (state D T ω) - H D.x - compensator D H ω)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm he)
  unfold localNoise
  rw [ht.limUnder_eq]
  ring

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

private theorem real_time (g : ℝ≥0 → ℝ) (T : ℝ≥0) :
    (∫ s in Set.Ioc 0 T, g s ∂leb) = ∫ s in (0:ℝ)..(T:ℝ), g s.toNNReal := by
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
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hm, e.integral_map]
  simp

omit [DecidableEq J] in
theorem compensator_eq (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, compensator D H ω = ∫ s in (0:ℝ)..(T:ℝ), generator D H s.toNNReal ω := by
  have hb : ∀ᵐ ω ∂μ, ∀ i j, ContinuousOn (fun s => D.b i j s ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (D.diff i j).cont
  filter_upwards [D.drift, hb, ae_all_iff.mpr (fun i => (D.proc i).cont)] with ω ha bc xc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr xc
  have d : ContDiff ℝ 1 (fderiv ℝ H) := h.fderiv_right (by norm_num)
  have p i : ContinuousOn (fun t => first D H i t ω) (Set.Icc 0 T) :=
    (d.continuous.comp_continuousOn cv).clm_apply continuousOn_const
  have q i k : ContinuousOn (fun t => second D H i k t ω) (Set.Icc 0 T) :=
    (((d.continuous_fderiv (by norm_num)).comp_continuousOn cv).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  have u i : IntegrableOn (fun t => first D H i t ω * D.a i t ω) (Set.Ioc 0 T) leb := integrableOn_of_continuousOn ((p i).mul (ha i))
  have v i k j : IntegrableOn (fun t => second D H i k t ω * D.b i j t ω * D.b k j t ω) (Set.Ioc 0 T) leb := integrableOn_of_continuousOn (((q i k).mul (bc i j)).mul (bc k j))
  have v₁ i k := integrable_finsetSum univ (fun j _ => v i k j)
  have v₂ i := integrable_finsetSum univ (fun k _ => v₁ i k)
  rw [← real_time (fun s => generator D H s ω)]
  simp_rw [generator_eq]
  rw [integral_add (integrable_finsetSum _ fun i _ => u i)
    ((integrable_finsetSum _ fun i _ => v₂ i).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => u i), integral_finsetSum _ (fun i _ => v₂ i)]
  unfold compensator cov
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => v₁ i k)]
  exact sum_congr rfl fun k _ => (integral_finsetSum _ (fun j _ => v i k j)).symm

/-- Même diffusion représentée sur chaque horizon. -/
structure Horizons (D : Diffusion I J ℱ μ T) where
  atTime : (t : ℝ≥0) → t ≤ T → Diffusion I J ℱ μ t
  initial : ∀ t ht, (atTime t ht).x = D.x
  drivers : ∀ t ht, (atTime t ht).W = D.W
  states : ∀ t ht, (atTime t ht).X = D.X
  drifts : ∀ t ht, (atTime t ht).a = D.a
  amplitudes : ∀ t ht, (atTime t ht).b = D.b

def value (H : (I → ℝ) → ℝ) (t : ℝ) (ω : Ω) := H (state D t.toNNReal ω)
def rate (H : (I → ℝ) → ℝ) (t : ℝ) (ω : Ω) := generator D H t.toNNReal ω

omit [DecidableEq J] in
theorem regular (h : ContDiff ℝ 2 H) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t => value D H t ω) (Set.Icc 0 (T:ℝ)) ∧
      IntervalIntegrable (fun t => rate D H t ω) volume 0 (T:ℝ) := by
  have hb : ∀ᵐ ω ∂μ, ∀ i j, ContinuousOn (fun s => D.b i j s ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (D.diff i j).cont
  filter_upwards [D.drift, hb, ae_all_iff.mpr (fun i => (D.proc i).cont)] with ω ha bc xc
  have cv : ContinuousOn (fun t => state D t ω) (Set.Icc 0 T) := continuousOn_pi.mpr xc
  have d : ContDiff ℝ 1 (fderiv ℝ H) := h.fderiv_right (by norm_num)
  have p i : ContinuousOn (fun t => first D H i t ω) (Set.Icc 0 T) :=
    (d.continuous.comp_continuousOn cv).clm_apply continuousOn_const
  have q i k : ContinuousOn (fun t => second D H i k t ω) (Set.Icc 0 T) :=
    (((d.continuous_fderiv (by norm_num)).comp_continuousOn cv).clm_apply
      continuousOn_const).clm_apply continuousOn_const

  have cg : ContinuousOn (fun s => generator D H s ω) (Set.Icc 0 T) := by
    simp_rw [generator_eq]
    exact (continuousOn_finsetSum _ fun i _ => (p i).mul (ha i)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun j _ =>
          ((q i k).mul (bc i j)).mul (bc k j)))
  have ct : ContinuousOn Real.toNNReal (Set.Icc 0 (T:ℝ)) := by fun_prop
  have maps : Set.MapsTo Real.toNNReal (Set.Icc 0 (T:ℝ)) (Set.Icc 0 T) :=
    fun t ht => ⟨zero_le, by simpa using Real.toNNReal_mono ht.2⟩
  refine ⟨(h.continuous.comp_continuousOn cv).comp ct maps, ?_⟩
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le T.coe_nonneg]
  exact cg.comp ct maps

/-- Une modification continue de la limite des intégrales tronquées. -/
theorem process_ito (F : Horizons D) (h : ContDiff ℝ 2 H) :
    ∃ N : ℝ → Ω → ℝ,
      (∀ t ht, N (t:ℝ≥0) =ᵐ[μ] localNoise (F.atTime t ht) h) ∧
      ∀ᵐ ω ∂μ, ContinuousOn (fun t => N t ω) (Set.Icc 0 (T:ℝ)) ∧
        ∀ t ∈ Set.Icc 0 (T:ℝ), value D H t ω =
          H D.x + (∫ s in 0..t, rate D H s ω) + N t ω := by
  refine ⟨fun t ω => value D H t ω - H D.x - ∫ s in 0..t, rate D H s ω, ?_, ?_⟩
  · intro t ht
    filter_upwards [finite_ito (F.atTime t ht) h, compensator_eq (F.atTime t ht) h]
      with ω e c
    rw [c, F.initial] at e
    have st (s) : state (F.atTime t ht) s ω = state D s ω := by
      funext i
      simp only [state, F.states]
    have ge (s) : generator (F.atTime t ht) H s ω = generator D H s ω := by
      simp only [generator_eq, first, second, st, F.drifts, F.amplitudes]
    simp only [st, ge] at e
    simp only [value, rate, Real.toNNReal_coe]
    linarith
  · filter_upwards [regular D h] with ω hr
    have cp := intervalIntegral.continuousOn_primitive_interval' hr.2 Set.left_mem_uIcc
    rw [Set.uIcc_of_le T.coe_nonneg] at cp
    exact ⟨(hr.1.sub continuousOn_const).sub cp, fun t _ => by ring⟩

omit [DecidableEq J] in
/-- Fubini et centrage du bruit de la version continue. -/
theorem mean_balance {N : ℝ → Ω → ℝ}
    (balance : ∀ᵐ ω ∂μ, ∀ t ∈ Set.Icc 0 (T:ℝ), value D H t ω =
      H D.x + (∫ s in 0..t, rate D H s ω) + N t ω)
    (center : ∀ t ∈ Set.Icc 0 (T:ℝ), Integrable (N t) μ ∧ ∫ ω, N t ω ∂μ = 0)
    (hi : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 (T:ℝ))).prod μ)) :
    ∀ t ∈ Set.Icc 0 (T:ℝ), (∫ ω, value D H t ω ∂μ) =
      H D.x + ∫ s in 0..t, ∫ ω, rate D H s ω ∂μ := by
  intro t ht
  have it : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_right ht.2)) le_rfl)
  rw [integral_congr_ae (balance.mono fun ω e => e t ht)]
  simp_rw [intervalIntegral.integral_of_le ht.1]
  have ir : Integrable (fun ω => ∫ s in Set.Ioc 0 t, rate D H s ω) μ := it.integral_prod_right
  have ia : Integrable (fun ω => H D.x + ∫ s in Set.Ioc 0 t, rate D H s ω) μ :=
    (integrable_const _).add ir
  rw [integral_add ia (center t ht).1, (center t ht).2, add_zero,
    integral_add (integrable_const _) ir, ← integral_integral_swap it]
  simp

/-- Dérivation du bilan moyen à l'intérieur de l'intervalle. -/
theorem differentiate_mean {v g : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (eq : ∀ t ∈ Set.Icc 0 T, v t = c + ∫ s in 0..t, g s)
    (hi : IntervalIntegrable g volume 0 T) :
    (∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → HasDerivAt v (g t) t) ∧
    (Continuous g → ∀ t ∈ Set.Ioo 0 T, HasDerivAt v (g t) t) := by
  have near (t) (ht : t ∈ Set.Ioo 0 T) : v =ᶠ[𝓝 t] (fun u => c + ∫ s in 0..u, g s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact eq u (Set.Ioo_subset_Icc_self hu)
  constructor
  · filter_upwards [hi.ae_hasDerivAt_integral] with t hd ht
    rw [Set.uIcc_of_le hT] at hd
    exact ((hd (Set.Ioo_subset_Icc_self ht) 0 ⟨le_rfl,hT⟩).const_add c).congr_of_eventuallyEq (near t ht)
  · intro hc t ht
    exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add c).congr_of_eventuallyEq (near t ht)

def storage (x : Fin 1 → ℝ) := x 0 ^ 2 / 2
theorem storage_smooth : ContDiff ℝ 2 storage := by unfold storage; fun_prop

theorem quadratic_ito (Y : Diffusion (Fin 1) J ℱ μ T) :
    ∀ᵐ ω ∂μ, Y.X 0 T ω ^ 2 / 2 = Y.x 0 ^ 2 / 2 +
      compensator Y storage ω + localNoise Y storage_smooth ω :=
  finite_ito Y storage_smooth

theorem expected_ito (F : Horizons D) (h : ContDiff ℝ 2 H)
    (center : ∀ t ht, Integrable (localNoise (F.atTime t ht) h) μ ∧
      ∫ ω, localNoise (F.atTime t ht) h ω ∂μ = 0)
    (hi : Integrable (Function.uncurry (rate D H))
      ((volume.restrict (Set.Ioc 0 (T:ℝ))).prod μ)) :
    let v := fun t => ∫ ω, value D H t ω ∂μ
    let g := fun t => ∫ ω, rate D H t ω ∂μ
    (∀ t ∈ Set.Icc 0 (T:ℝ), v t = H D.x + ∫ s in 0..t, g s) ∧
    (∀ᵐ t ∂volume, t ∈ Set.Ioo 0 (T:ℝ) → HasDerivAt v (g t) t) ∧
    (Continuous g → ∀ t ∈ Set.Ioo 0 (T:ℝ), HasDerivAt v (g t) t) := by
  obtain ⟨N, modif, paths⟩ := process_ito D F h
  have cn (t : ℝ) (ht : t ∈ Set.Icc 0 (T:ℝ)) : Integrable (N t) μ ∧ ∫ ω, N t ω ∂μ = 0 := by
    let u : ℝ≥0 := ⟨t,ht.1⟩
    have hu : u ≤ T := ht.2
    have e : N t =ᵐ[μ] localNoise (F.atTime u hu) h := modif u hu
    exact ⟨(center u hu).1.congr e.symm, (integral_congr_ae e).trans (center u hu).2⟩
  have eq := mean_balance D (paths.mono fun _ hp => hp.2) cn hi
  refine ⟨eq, differentiate_mean T.coe_nonneg eq ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hi.integral_prod_left

private def proj : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private theorem storage_deriv : fderiv ℝ storage = fun x => x 0 • proj := by
  funext x
  have e : HasDerivAt (fun t : ℝ => t^2/2) (x 0) (proj x) := by
    convert ((hasDerivAt_id (proj x)).pow 2).div_const 2 using 1 <;>
      first | rfl | simp [proj]
  exact (e.comp_hasFDerivAt x proj.hasFDerivAt).fderiv

theorem quadratic_generator (Y : Diffusion (Fin 1) (Fin 1) ℱ μ T)
    (t : ℝ≥0) (ω : Ω) (a σ : ℝ)
    (drift : Y.a 0 t ω = -a * Y.X 0 t ω) (amp : Y.b 0 0 t ω = σ) :
    generator Y storage t ω = -a * (Y.X 0 t ω)^2 + σ^2/2 := by
  have q (x : Fin 1 → ℝ) : fderiv ℝ (fderiv ℝ storage) x = proj.smulRight proj := by
    rw [storage_deriv]
    exact (proj.smulRight proj).hasFDerivAt.fderiv
  rw [generator_eq]
  simp only [Fin.sum_univ_one, first, second, pd, pd2, q]
  rw [storage_deriv, drift, amp]
  simp [proj, state]
  ring

end TST.FiniteIto
