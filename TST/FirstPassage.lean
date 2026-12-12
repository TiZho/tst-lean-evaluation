module

public import TST.Generator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime

@[expose] public section
noncomputable section
namespace TST.FirstPassage
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

variable {a b r ε x : ℝ} {V : ℝ → ℝ}

/-- The double integral in 16.8, with time scale 1/(r ε). -/
def meanTime (V : ℝ → ℝ) (a b r ε x : ℝ) : ℝ :=
  (r * ε)⁻¹ * ∫ y in x..b, exp (V y / ε) * ∫ z in a..y, exp (-V z / ε)

/-- Generator before absorption, with derivatives taken on the closed interval. -/
def generator (V : ℝ → ℝ) (a b r ε : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  let D := fun g : ℝ → ℝ => derivWithin g (Icc a b)
  r * (ε * D (D f) y - D V y * D f y)

theorem meanTime_nonneg (V : ℝ → ℝ) (hr : 0 < r) (hε : 0 < ε) (hx : x ∈ Icc a b) :
    0 ≤ meanTime V a b r ε x := by
  apply mul_nonneg (inv_nonneg.mpr (mul_pos hr hε).le)
  apply intervalIntegral.integral_nonneg hx.2
  intro y hy
  exact mul_nonneg (exp_pos _).le
    (intervalIntegral.integral_nonneg (hx.1.trans hy.1) fun _ _ => (exp_pos _).le)

@[simp] theorem meanTime_right (V : ℝ → ℝ) (a b r ε : ℝ) : meanTime V a b r ε b = 0 := by
  simp [meanTime]

/-- The explicit candidate solves the backward Poisson equation up to both
endpoints, with a Neumann condition at the reflecting endpoint. -/
theorem meanTime_poisson (hab : a < b) (hr : 0 < r) (hε : 0 < ε)
    (hV : ContDiffOn ℝ 2 V (Icc a b)) :
    let u := meanTime V a b r ε
    ContDiffOn ℝ 2 u (Icc a b) ∧ derivWithin u (Icc a b) a = 0 ∧
      ∀ y ∈ Icc a b, generator V a b r ε u y = -1 := by
  intro u
  let S := Icc a b
  let w y := exp (-V y / ε)
  let A y := ∫ z in a..y, w z
  let B y := exp (V y / ε)
  let g y := (r * ε)⁻¹ * (-(B y * A y))
  have unique := uniqueDiffOn_Icc hab
  have cw : ContinuousOn w S := continuous_exp.comp_continuousOn (hV.continuousOn.neg.div_const ε)
  have dA (y) (hy : y ∈ S) : HasDerivWithinAt A (w y) S y := by
    have : Fact (y ∈ Icc a b) := ⟨hy⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hy.1 (cw.mono (Icc_subset_Icc_right hy.2)))
      (cw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (cw y hy)
  have cA : ContDiffOn ℝ 1 A S := by
    apply (contDiffOn_one_iff_derivWithin unique).mpr
    exact ⟨fun y hy => (dA y hy).differentiableWithinAt,
      cw.congr fun y hy => (dA y hy).derivWithin (unique y hy)⟩
  have cB : ContDiffOn ℝ 1 B S := ((hV.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).div_const ε).exp
  have cBA := cB.continuousOn.mul cA.continuousOn
  have du (y) (hy : y ∈ S) : HasDerivWithinAt u (g y) S y := by
    have : Fact (y ∈ Icc a b) := ⟨hy⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_left
      (ContinuousOn.intervalIntegrable_of_Icc hy.2 (cBA.mono (Icc_subset_Icc_left hy.1)))
      (cBA.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (cBA y hy)).const_mul _
  have first (y) (hy : y ∈ S) := (du y hy).derivWithin (unique y hy)
  refine ⟨?_, ?_, ?_⟩
  · have cg : ContDiffOn ℝ 1 g S := contDiffOn_const.mul (cB.mul cA).neg
    exact (contDiffOn_succ_iff_derivWithin (n := 1) unique).mpr
      ⟨fun y hy => (du y hy).differentiableWithinAt, by simp, cg.congr first⟩
  · rw [first a ⟨le_rfl, hab.le⟩]
    simp [g, A]
  · intro y hy
    have dV := (hV.differentiableOn (by decide) y hy).hasDerivWithinAt
    have dB := (dV.div_const ε).exp
    have dg := (((dB.mul (dA y hy)).neg).const_mul ((r * ε)⁻¹))
    have second := (dg.congr first (first y hy)).derivWithin (unique y hy)
    change r * (ε * derivWithin (derivWithin u S) S y - derivWithin V S y * derivWithin u S y) = -1
    rw [second, first y hy]
    have cancel : exp (V y / ε) * w y = 1 := by
      rw [show w y = exp (-V y / ε) from rfl, ← exp_add, neg_div, add_neg_cancel, exp_zero]
    dsimp only [g, B, Pi.mul_apply, S] at *
    field_simp [hr.ne', hε.ne']
    nlinarith [congrArg (fun z => ε * z) cancel]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {fil : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

/-- The first visit to b, including time zero and allowing infinite hitting times. -/
def passage (X : ℝ≥0 → Ω → ℝ) (b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  hittingAfter X {b} 0 ω

/-- Martingale problem for the reflected diffusion stopped at b.
The domain of the generator imposes reflection through the Neumann condition at a.
The compensator runs only up to the first visit to b. -/
structure ReflectedDiffusion (P : Measure Ω) (fil : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (V : ℝ → ℝ) (a b r ε x : ℝ) : Prop where
  initial : ∀ ω, X 0 ω = x
  adapted : Adapted fil X
  paths : ∀ ω, Continuous (fun t => X t ω)
  state : ∀ t ω, X t ω ∈ Icc a b
  absorbed : ∀ ω s t, s ≤ t → X s ω = b → X t ω = b
  tests : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc a b) → derivWithin f (Icc a b) a = 0 →
    Martingale (fun t ω => f (X t ω) -
      ∫ s in 0..(min (t : ℝ≥0∞) (passage X b ω)).toReal,
        generator V a b r ε f (X s.toNNReal ω)) fil P

namespace ReflectedDiffusion
variable (D : ReflectedDiffusion P fil X V a b r ε x)
include D

theorem reached (ω : Ω) (t : ℝ≥0) : passage X b ω ≤ t ↔ X t ω = b := by
  constructor
  · intro ht
    let A := {s : ℝ≥0 | 0 ≤ s ∧ X s ω ∈ ({b} : Set ℝ)}
    have closed : IsClosed A :=
      isClosed_Ici.inter (isClosed_singleton.preimage (D.paths ω))
    change hittingAfter X {b} 0 ω ≤ (t : WithTop ℝ≥0) at ht
    rw [hittingAfter] at ht
    split_ifs at ht with ex
    · have h := closed.csInf_mem ex (OrderBot.bddBelow A)
      exact D.absorbed ω _ _ (WithTop.coe_le_coe.mp ht) h.2
    · exact (not_le_of_gt (WithTop.coe_lt_top t) ht).elim
  · intro hit
    exact hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ t) (show X t ω ∈ ({b} : Set ℝ) from hit)

theorem stopping : IsStoppingTime fil (passage X b) := by
  intro t
  change MeasurableSet[fil t] {ω | passage X b ω ≤ (t : ℝ≥0∞)}
  simp_rw [D.reached]
  exact (D.adapted t) (measurableSet_singleton b)

theorem passage_measurable : Measurable (passage X b) := by
  apply measurable_of_Iic
  intro t
  by_cases ht : t = ∞
  · simp [ht]
  lift t to ℝ≥0 using ht
  exact fil.le t _ (D.stopping t)

/-- Applying the Neumann test gives a martingale with the truncated hitting
time as compensator. The passage time is still allowed to be infinite. -/
theorem time_martingale (hab : a < b) (hr : 0 < r) (hε : 0 < ε)
    (hV : ContDiffOn ℝ 2 V (Icc a b)) :
    Martingale (fun t ω => meanTime V a b r ε (X t ω) +
      (min (t : ℝ≥0∞) (passage X b ω)).toReal) fil P := by
  obtain ⟨smooth, reflect, equation⟩ := meanTime_poisson hab hr hε hV
  have mar := D.tests _ smooth reflect
  have drift (t : ℝ≥0) (ω : Ω) :
      (∫ s in 0..(min (t : ℝ≥0∞) (passage X b ω)).toReal,
        generator V a b r ε (meanTime V a b r ε) (X s.toNNReal ω)) =
        -(min (t : ℝ≥0∞) (passage X b ω)).toReal := by
    rw [intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ))
      (fun s _ => equation _ (D.state s.toNNReal ω))]
    simp
  simpa only [drift, sub_neg_eq_add] using mar

variable [IsProbabilityMeasure P]

/-- Dynkin's identity at every deterministic horizon, before any integrability
assumption on the untruncated hitting time. -/
theorem truncated_balance (hab : a < b) (hr : 0 < r) (hε : 0 < ε)
    (hV : ContDiffOn ℝ 2 V (Icc a b)) (n : ℕ) :
    let u := meanTime V a b r ε
    let T ω := (min (n : ℝ≥0∞) (passage X b ω)).toReal
    Integrable T P ∧ Integrable (fun ω => u (X n ω)) P ∧
      (∫ ω, u (X n ω) ∂P) = u x - ∫ ω, T ω ∂P := by
  intro u T
  have mar := D.time_martingale hab hr hε hV
  have bounded : Integrable T P := by
    refine Integrable.of_bound (measurable_const.min D.passage_measurable).ennreal_toReal.aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_left _ _)).trans_eq (ENNReal.toReal_natCast n)
  have both : Integrable (fun ω => u (X n ω) + T ω) P := by
    simpa only [ENNReal.coe_natCast] using mar.integrable n
  have iu := (integrable_add_iff_integrable_left' bounded).mp both
  refine ⟨bounded, iu, ?_⟩
  have eq := mar.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
  simp [D.initial] at eq
  change u x = ∫ ω, u (X n ω) + T ω ∂P at eq
  rw [integral_add iu bounded] at eq
  exact eq_sub_of_add_eq eq.symm

/-- Monotone convergence bounds the extended expectation, even if a path
could in principle avoid the absorbing boundary forever. -/
theorem passage_bound (hab : a < b) (hr : 0 < r) (hε : 0 < ε)
    (hV : ContDiffOn ℝ 2 V (Icc a b)) :
    (∫⁻ ω, passage X b ω ∂P) ≤ ENNReal.ofReal (meanTime V a b r ε x) := by
  let T (n : ℕ) ω := min (n : ℝ≥0∞) (passage X b ω)
  have sup : passage X b = ⨆ n, T n := by
    funext ω
    rw [iSup_apply]
    change passage X b ω = ⨆ n : ℕ, (n : ℝ≥0∞) ⊓ passage X b ω
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  have mono : Monotone T := fun _ _ h _ => min_le_min (Nat.cast_le.mpr h) le_rfl
  rw [sup]
  simp only [iSup_apply]
  rw [lintegral_iSup (f := T) (fun _ => measurable_const.min D.passage_measurable) mono]
  apply iSup_le
  intro n
  obtain ⟨bounded, _, eq⟩ := D.truncated_balance hab hr hε hV n
  have nonneg : 0 ≤ ∫ ω, meanTime V a b r ε (X n ω) ∂P :=
    integral_nonneg fun ω => meanTime_nonneg V hr hε (D.state _ ω)
  have bound := sub_nonneg.mp (eq ▸ nonneg : 0 ≤ meanTime V a b r ε x -
    ∫ ω, (T n ω).toReal ∂P)
  have finite (ω) : T n ω ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _)
  have hm : Measurable (T n) := measurable_const.min D.passage_measurable
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun ω => (finite ω).lt_top)] at bound
  have total : (∫⁻ ω, T n ω ∂P) ≠ ∞ :=
    (integrable_toReal_iff hm.aemeasurable (ae_of_all _ finite)).mp bounded
  exact (ENNReal.ofReal_toReal total).symm.le.trans (ENNReal.ofReal_le_ofReal bound)

/-- Theorem 16.8. The first visit is almost surely finite and integrable,
and its expected time is the scale and speed integral. -/
theorem expected_passage (hr : 0 < r) (hε : 0 < ε) (hV : ContDiffOn ℝ 2 V (Icc a b)) :
    (∀ᵐ ω ∂P, passage X b ω < ∞) ∧ Integrable (fun ω => (passage X b ω).toReal) P ∧
    (∫ ω, (passage X b ω).toReal ∂P) = meanTime V a b r ε x := by
  have hx : x ∈ Icc a b := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    simpa only [D.initial] using D.state 0 ω
  rcases (hx.1.trans hx.2).eq_or_lt with same | hab
  · have xb := le_antisymm hx.2 (same ▸ hx.1)
    have hit (ω) : passage X b ω = 0 := nonpos_iff_eq_zero.mp
      ((D.reached ω 0).mpr ((D.initial ω).trans xb))
    simp [hit, xb]
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (D.passage_bound hab hr hε hV)
  have ae := ae_lt_top D.passage_measurable finite
  have int := integrable_toReal_of_lintegral_ne_top D.passage_measurable.aemeasurable finite
  refine ⟨ae, int, Eq.symm ?_⟩
  let u := meanTime V a b r ε
  let boundary (n : ℕ) := ∫ ω, u (X n ω) ∂P
  apply Generator.exit_time P (fun ω => (passage X b ω).toReal) (u x) boundary int
    (fun _ => ENNReal.toReal_nonneg)
  · intro n
    refine (D.truncated_balance hab hr hε hV n).2.2.trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [ae] with ω hω
    rw [ENNReal.toReal_min (ENNReal.natCast_ne_top n) hω.ne, ENNReal.toReal_natCast, min_comm]
  · obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (meanTime_poisson hab hr hε hV).1.continuousOn
    have tend : Tendsto boundary atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
      · exact fun n => (D.truncated_balance hab hr hε hV n).2.1.aestronglyMeasurable
      · exact integrable_const _
      · exact fun n => ae_of_all _ fun ω => bound _ (D.state n ω)
      · filter_upwards [ae] with ω hω
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω.ne
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hit := (D.reached ω n).mp (by
          rw [ENNReal.coe_natCast]
          exact hN.le.trans (Nat.cast_le.mpr hn))
        simp [hit, u]
    simpa using tend

/-- Two realizations may live on different probability spaces. At fixed
landscape and noise scale, multiplying mobility divides the mean time. -/
theorem mobility_scaling {Ω' : Type*} [m' : MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {fil' : Filtration ℝ≥0 m'} {Y : ℝ≥0 → Ω' → ℝ} {k : ℝ}
    (other : ReflectedDiffusion P' fil' Y V a b (k * r) ε x)
    (hk : 0 < k) (hr : 0 < r) (hε : 0 < ε) (hV : ContDiffOn ℝ 2 V (Icc a b)) :
    (∫ ω, (passage Y b ω).toReal ∂P') = (∫ ω, (passage X b ω).toReal ∂P) / k := by
  rw [(other.expected_passage (mul_pos hk hr) hε hV).2.2, (D.expected_passage hr hε hV).2.2]
  unfold meanTime
  rw [mul_assoc k r ε, mul_inv, div_eq_mul_inv]
  ring

end ReflectedDiffusion

/-- Flat landscape, including a start at either endpoint. -/
theorem meanTime_flat (a b r ε x c : ℝ) :
    meanTime (fun _ => c) a b r ε x = ((b - a)^2 - (x - a)^2) / (2 * r * ε) := by
  have inner y : exp (c / ε) * (∫ _ in a..y, exp (-c / ε)) = y - a := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_left_comm, ← exp_add,
      neg_div, add_neg_cancel, exp_zero, mul_one]
  unfold meanTime
  simp_rw [inner]
  rw [intervalIntegral.integral_sub (f := fun y : ℝ => y) (continuous_id.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
  rw [smul_eq_mul, integral_id, mul_assoc (2 : ℝ) r ε, div_eq_mul_inv _ (2 * (r * ε)), mul_inv]
  ring

end TST.FirstPassage
