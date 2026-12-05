module

public import Mathlib.Probability.Martingale.Basic
public import TST.Langevin
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Set
open scoped NNReal

variable {d : ℕ}

def gibbs (H : Space d → ℝ) (Z : ℝ) : Measure (Space d) :=
  volume.withDensity fun x => ENNReal.ofReal (density H Z x)

private theorem measurable_density {H : Space d → ℝ} (h : Continuous H) (Z : ℝ) :
    Measurable (fun x => ENNReal.ofReal (density H Z x)) :=
  (continuous_const.mul (Real.continuous_exp.comp h.neg)).measurable.ennreal_ofReal

theorem gibbs_integral {H : Space d → ℝ} (h : Continuous H) {Z : ℝ} (hz : 0 < Z)
    (f : Space d → ℝ) : ∫ x, f x ∂gibbs H Z = ∫ x, density H Z x * f x := by
  rw [gibbs, integral_withDensity_eq_integral_toReal_smul (measurable_density h Z)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp [density, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hz.le) (Real.exp_pos _).le)]

theorem gibbs_probability {H : Space d → ℝ} {Z : ℝ}
    (mass : ∫ x, Real.exp (-H x) = Z) (hz : 0 < Z) : IsProbabilityMeasure (gibbs H Z) := by
  have int : Integrable (fun x => Real.exp (-H x)) :=
    .of_integral_ne_zero (mass.trans_ne hz.ne')
  have hp : Integrable (density H Z) := int.const_mul _
  constructor
  rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun x =>
      mul_nonneg (inv_nonneg.mpr hz.le) (Real.exp_pos _).le), normalized H mass hz]
  simp

private theorem partial_smooth {f : Space d → ℝ} {n : ℕ} (h : ContDiff ℝ (n + 1 : ℕ) f)
    (i : Fin d) : ContDiff ℝ n (partialD i f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_compact {f : Space d → ℝ} (h : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialD i f) := h.fderiv_apply ℝ (coord i)

/-- The compact test supplies all integrability and boundary conditions. -/
theorem gibbs_parts {H f : Space d → ℝ} (h : ContDiff ℝ 1 H) {Z : ℝ} (hz : 0 < Z)
    (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f) (j : Fin d) :
    (∫ x, partialD j H x * f x ∂gibbs H Z) = ∫ x, partialD j f x ∂gibbs H Z := by
  let p := density H Z
  have hp : ContDiff ℝ 1 p := contDiff_const.mul h.neg.exp
  have cd (g : Space d → ℝ) (hg : ContDiff ℝ 1 g) : Continuous (partialD j g) :=
    (partial_smooth (n := 0) hg j).continuous
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := p) (g := f) (v := coord j)
    (((cd p hp).mul hf.continuous).integrable_of_hasCompactSupport cf.mul_left)
    ((hp.continuous.mul (cd f hf)).integrable_of_hasCompactSupport (partial_compact cf j).mul_left)
    ((hp.continuous.mul hf.continuous).integrable_of_hasCompactSupport cf.mul_left)
    (fun x _ => hp.differentiable one_ne_zero x) (fun x _ => hf.differentiable one_ne_zero x)
  rw [gibbs_integral h.continuous hz, gibbs_integral h.continuous hz]
  change (∫ x, p x * partialD j f x) = -∫ x, partialD j p x * f x at ibp
  rw [ibp, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [show partialD j p x = _ from density_partial (h.differentiable one_ne_zero) Z j x]
  ring

/-- Backward Langevin generator in observed coordinates with noise covariance 2R. -/
def langevinGenerator (J R : Matrix (Fin d) (Fin d) ℝ) (H f : Space d → ℝ) (x : Space d) :=
  ∑ i, ∑ j, ((J i j - R i j) * (partialD j H x * partialD i f x) +
    R i j * partialD j (partialD i f) x)

/-- Infinitesimal invariance on compactly supported C² observables. -/
theorem gibbs_generator_zero (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    {H f : Space d → ℝ} (h : ContDiff ℝ 1 H) {Z : ℝ} (hz : 0 < Z)
    (mass : ∫ x, Real.exp (-H x) = Z) (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) :
    ∫ x, langevinGenerator J R H f x ∂gibbs H Z = 0 := by
  let μ := gibbs H Z
  let : IsProbabilityMeasure μ := gibbs_probability mass hz
  have fd (i) := partial_smooth (n := 1) hf i
  have fc (i) := partial_compact cf i
  let a (i j : Fin d) (x : Space d) := partialD j H x * partialD i f x
  let q (i j : Fin d) := partialD j (partialD i f)
  have ia (i j) : Integrable (a i j) μ :=
    (((partial_smooth (n := 0) h j).continuous).mul (fd i).continuous).integrable_of_hasCompactSupport
      (fc i).mul_left
  have iq (i j) : Integrable (q i j) μ :=
    (partial_smooth (n := 0) (fd i) j).continuous.integrable_of_hasCompactSupport
      (partial_compact (fc i) j)
  have parts (i j) : (∫ x, a i j x ∂μ) = ∫ x, q i j x ∂μ := gibbs_parts h hz (fd i) (fc i) j
  have symm (i j : Fin d) : q i j = q j i := by
    funext x
    have df := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
    change fderiv ℝ (fun y => fderiv ℝ f y (coord i)) x (coord j) =
      fderiv ℝ (fun y => fderiv ℝ f y (coord j)) x (coord i)
    rw [fderiv_clm_apply (df x) (differentiableAt_const (c := coord i)),
      fderiv_clm_apply (df x) (differentiableAt_const (c := coord j))]
    simpa using hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp) (coord j) (coord i)
  let A (i j : Fin d) := J i j * ∫ x, q i j x ∂μ
  have anti (i j) : A j i = -(A i j) := by
    dsimp [A]
    rw [show J j i = -J i j from congrFun (congrFun skew i) j, symm j i, neg_mul]
  have cancel : ∑ i, ∑ j, A i j = 0 := by
    have swap := Finset.sum_comm (f := A) (s := Finset.univ) (t := Finset.univ)
    conv_rhs at swap =>
      enter [2, i, 2, j]
      rw [anti i j]
    simp only [Finset.sum_neg_distrib] at swap
    linarith
  let G (i j : Fin d) (x : Space d) := (J i j - R i j) * a i j x + R i j * q i j x
  have iG (i j) : Integrable (G i j) μ :=
    ((ia i j).const_mul _).add ((iq i j).const_mul _)
  change (∫ x, ∑ i, ∑ j, G i j x ∂μ) = 0
  rw [← cancel, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => iG i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => iG i j)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [G, A]
  rw [integral_add ((ia i j).const_mul _) ((iq i j).const_mul _), integral_const_mul,
    integral_const_mul, parts]
  ring

theorem gibbs_second_moment {H : Space d → ℝ} (h : Continuous H) {Z : ℝ} (hz : 0 < Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x))) :
    Integrable (fun x => ‖x‖^2) (gibbs H Z) := by
  apply (integrable_withDensity_iff_integrable_smul' (measurable_density h Z)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa [density, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hz.le) (Real.exp_pos _).le),
    smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using moment.const_mul Z⁻¹

/-- Integrated forward equation on [0,T], on compactly supported C² tests.
Time integrability is included so the Bochner integral cannot be a junk value. -/
def WeakForward (L : (Space d → ℝ) → Space d → ℝ) (T : ℝ)
    (ρ : ℝ → Measure (Space d)) : Prop :=
  ∀ t ∈ Icc 0 T, IsProbabilityMeasure (ρ t) ∧ Integrable (fun x => ‖x‖^2) (ρ t) ∧
    ∀ f, ContDiff ℝ 2 f → HasCompactSupport f →
      IntervalIntegrable (fun s => ∫ x, L f x ∂ρ s) volume 0 t ∧
      (∫ x, f x ∂ρ t) = (∫ x, f x ∂ρ 0) + ∫ s in 0..t, ∫ x, L f x ∂ρ s

/-- The constant Gibbs law solves the finite-second-moment weak forward equation
on every horizon for the (possibly nonreversible) Langevin generator. -/
theorem gibbs_weak_forward (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    {H : Space d → ℝ} (h : ContDiff ℝ 1 H) {Z : ℝ} (hz : 0 < Z)
    (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x))) (T : ℝ) :
    WeakForward (langevinGenerator J R H) T (fun _ => gibbs H Z) := by
  intro t _
  refine ⟨gibbs_probability mass hz, gibbs_second_moment h.continuous hz moment, ?_⟩
  intro f hf cf
  simp [gibbs_generator_zero J R skew h hz mass hf cf]

/-- The probability marginals of a solution of the martingale problem satisfy
the same integrated forward equation. The initial state can have any law. -/
theorem weak_forward_of_martingale {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fil : Filtration ℝ≥0 m)
    (X : ℝ → Ω → Space d) (xm : ∀ t, Measurable (X t)) (T : ℝ)
    (moment : ∀ t ∈ Icc 0 T, Integrable (fun ω => ‖X t ω‖^2) P)
    (L : (Space d → ℝ) → Space d → ℝ)
    (tests : ∀ f, ContDiff ℝ 2 f → HasCompactSupport f →
      Measurable (L f) ∧ Integrable (fun z : ℝ × Ω => L f (X z.1 z.2))
        ((volume.restrict (Ioc 0 T)).prod P) ∧
      Martingale (fun (t : ℝ≥0) ω => f (X t ω) - ∫ s in 0..(t : ℝ), L f (X s ω)) fil P) :
    WeakForward L T (fun t => P.map (X t)) := by
  intro t ht
  have prob (s : ℝ) : IsProbabilityMeasure (P.map (X s)) :=
    (Measure.isProbabilityMeasure_map_iff (xm s).aemeasurable).mpr inferInstance
  refine ⟨prob t, (integrable_map_measure (by fun_prop) (xm t).aemeasurable).mpr (moment t ht), ?_⟩
  intro f hf cf
  obtain ⟨ml,hi,mar⟩ := tests f hf cf
  have it : Integrable (fun z : ℝ × Ω => L f (X z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod P) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) le_rfl)
  have changeLaw (s : ℝ) : (∫ x, L f x ∂P.map (X s)) = ∫ ω, L f (X s ω) ∂P :=
    integral_map (xm s).aemeasurable ml.aestronglyMeasurable
  simp_rw [changeLaw]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr it.integral_prod_left, ?_⟩
  rw [integral_map (xm t).aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map (xm 0).aemeasurable hf.continuous.aestronglyMeasurable]
  have mean := mar.setIntegral_eq (show (0 : ℝ≥0) ≤ ⟨t, ht.1⟩ from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ, NNReal.coe_zero, intervalIntegral.integral_same,
    sub_zero] at mean
  change (∫ ω, f (X 0 ω) ∂P) = ∫ ω, f (X t ω) - ∫ s in 0..t, L f (X s ω) ∂volume ∂P at mean
  simp_rw [intervalIntegral.integral_of_le ht.1] at mean
  let : IsProbabilityMeasure (P.map (X t)) := prob t
  have intf := (integrable_map_measure (μ := P) hf.continuous.aestronglyMeasurable (xm t).aemeasurable).mp
    (hf.continuous.integrable_of_hasCompactSupport cf)
  change Integrable (fun ω => f (X t ω)) P at intf
  have ir : Integrable (fun ω => ∫ s in Ioc 0 t, L f (X s ω)) P := it.integral_prod_right
  rw [integral_sub intf ir] at mean
  have swap := integral_integral_swap (f := fun s ω => L f (X s ω)) it
  rw [← swap] at mean
  rw [intervalIntegral.integral_of_le ht.1]
  linarith

theorem generator_test (J R : Matrix (Fin d) (Fin d) ℝ) {H f : Space d → ℝ}
    (h : ContDiff ℝ 1 H) (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) :
    Continuous (langevinGenerator J R H f) ∧ HasCompactSupport (langevinGenerator J R H f) := by
  constructor
  · apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (continuous_const.mul (((partial_smooth (n := 0) h j).continuous).mul
      (partial_smooth (n := 1) hf i).continuous)).add (continuous_const.mul
      (partial_smooth (n := 0) (partial_smooth (n := 1) hf i) j).continuous)
  · apply HasCompactSupport.intro' cf (isClosed_tsupport f)
    intro x hx
    have supp (g : Space d → ℝ) (i : Fin d) : tsupport (partialD i g) ⊆ tsupport g :=
      tsupport_fderiv_apply_subset ℝ (coord i)
    have first (i) : partialD i f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx₁ => hx (supp f i hx₁))
    have second (i j) : partialD j (partialD i f) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx₂ => hx (supp f i (supp (partialD i f) j hx₂)))
    simp [langevinGenerator, first, second]

/-- For Langevin, joint measurability suffices for time-space integrability on
compact tests, even when the drift is unbounded on the whole state space. -/
theorem langevin_marginals_weak_forward {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fil : Filtration ℝ≥0 m) (X : ℝ → Ω → Space d)
    (xm : Measurable (Function.uncurry X)) (T : ℝ)
    (moment : ∀ t ∈ Icc 0 T, Integrable (fun ω => ‖X t ω‖^2) P)
    (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ} (h : ContDiff ℝ 1 H)
    (mart : ∀ f, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun (t : ℝ≥0) ω => f (X t ω) -
        ∫ s in 0..(t : ℝ), langevinGenerator J R H f (X s ω)) fil P) :
    WeakForward (langevinGenerator J R H) T (fun t => P.map (X t)) := by
  apply weak_forward_of_martingale P fil X (fun t => xm.comp (measurable_const.prodMk measurable_id)) T moment
  intro f hf cf
  obtain ⟨cl,cs⟩ := generator_test J R h hf cf
  obtain ⟨C,hC⟩ := cs.exists_bound_of_continuous cl
  exact ⟨cl.measurable, Integrable.of_bound (cl.measurable.comp xm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => hC (X z.1 z.2)), mart f hf cf⟩

end TST.Langevin
