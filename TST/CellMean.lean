module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TST.CellMean
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

variable {E : Type*} [MeasurableSpace E] {N : ℕ} {a b δ : ℝ}

/-- The iid experiment is specified by the joint law of one pair. -/
abbrev iid (P : Measure (E × ℝ)) (N : ℕ) :=
  Measure.pi (fun _ : Fin N => P)

def cell (B : Set E) : Set (E × ℝ) := Prod.fst ⁻¹' B

def mean (P : Measure (E × ℝ)) (B : Set E) : ℝ :=
  ∫ z, z.2 ∂P[|cell B]

def slice (B : Set E) (s : Finset (Fin N)) (i : Fin N) : Set (E × ℝ) :=
  if i ∈ s then cell B else (cell B)ᶜ

/-- Atom of the selection indicators, including the excluded indices. -/
def pattern (B : Set E) (s : Finset (Fin N)) : Set (Fin N → E × ℝ) :=
  Set.univ.pi (slice B s)

omit [MeasurableSpace E] in
theorem mem_pattern {B : Set E} {s : Finset (Fin N)} {z : Fin N → E × ℝ} :
    z ∈ pattern B s ↔ ∀ i, i ∈ s ↔ (z i).1 ∈ B := by
  simp only [pattern, Set.mem_univ_pi, slice, cell]
  exact forall_congr' fun i => by split <;> simp_all

def estimate (s : Finset (Fin N)) (z : Fin N → E × ℝ) : ℝ :=
  (∑ i ∈ s, (z i).2) / s.card

def selected (B : Set E) (z : Fin N → E × ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => (z i).1 ∈ B)

def empirical (B : Set E) (z : Fin N → E × ℝ) : ℝ :=
  estimate (selected B z) z

theorem selection_ae (P : Measure (E × ℝ)) (s : Finset (Fin N))
    {B : Set E} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(iid P N)[|pattern B s], selected B z = s := by
  have meas : MeasurableSet (pattern B s) := by
    refine MeasurableSet.univ_pi fun i => ?_
    have hc : MeasurableSet (cell B) := measurable_fst hB
    unfold slice
    split <;> first | exact hc | exact hc.compl
  refine ae_cond_of_forall_mem meas fun z hz => ?_
  ext i
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (mem_pattern.mp hz i).symm

def radius (a b δ : ℝ) (n : ℕ) :=
  (b - a) * Real.sqrt (Real.log (2 / δ) / (2 * n))

variable {P : Measure (E × ℝ)} [IsProbabilityMeasure P] {B : Set E} {s : Finset (Fin N)}

/-- Conditioning on the full pattern factors the law into independent
pairs. Each selected pair has the law conditioned on membership in B. -/
theorem conditional_product (P : Measure (E × ℝ)) [IsProbabilityMeasure P]
    (B : Set E) (s : Finset (Fin N)) :
    (iid P N)[|pattern B s] = Measure.pi (fun i => P[|slice B s i]) := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [cond_apply' (.univ_pi ht), pattern, ← Set.pi_inter_distrib, iid,
    Measure.pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib, ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ => (cond_apply' (ht i) P).symm
  · exact fun _ _ _ _ _ => .inr (measure_ne_top _ _)

/-- The centered selected sum has Hoeffding parameter n_B (b-a)²/4. -/
theorem selected_sum (bounds : ∀ᵐ z ∂P, z.2 ∈ Icc a b)
    (positive : iid P N (pattern B s) ≠ 0) :
    HasSubgaussianMGF (fun z => ∑ i ∈ s, ((z i).2 - mean P B))
      (s.card * ((‖b - a‖₊ / 2) ^ 2)) ((iid P N)[|pattern B s]) := by
  let Q (i : Fin N) := P[|slice B s i]
  have pos (i : Fin N) : P (slice B s i) ≠ 0 := by
    rw [pattern, iid, Measure.pi_pi] at positive
    exact Finset.prod_ne_zero_iff.mp positive i (Finset.mem_univ _)
  have prob (i : Fin N) : IsProbabilityMeasure (Q i) := cond_isProbabilityMeasure (pos i)
  let f (z : E × ℝ) := z.2 - mean P B
  have indep : iIndepFun (fun i (z : Fin N → E × ℝ) => f (z i)) (Measure.pi Q) :=
    iIndepFun_pi (X := fun _ => f) (fun _ => (measurable_snd.sub_const _).aemeasurable)
  have subG (i : Fin N) (hi : i ∈ s) :
      HasSubgaussianMGF (fun z : Fin N → E × ℝ => f (z i)) ((‖b - a‖₊ / 2) ^ 2)
        (Measure.pi Q) := by
    have same : Q i = P[|cell B] := by simp [Q, slice, hi]
    have hb : ∀ᵐ z ∂Q i, z.2 ∈ Icc a b := cond_absolutelyContinuous.ae_le bounds
    have sg := hasSubgaussianMGF_of_mem_Icc measurable_snd.aemeasurable hb
    have center : (∫ z, z.2 ∂Q i) = mean P B := by rw [same]; rfl
    rw [center] at sg
    have mp := measurePreserving_eval Q i
    exact HasSubgaussianMGF.of_map (X := f) mp.measurable.aemeasurable (by rw [mp.map_eq]; exact sg)
  rw [conditional_product]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    HasSubgaussianMGF.sum_of_iIndepFun (s := s) (c := fun _ => (‖b - a‖₊ / 2) ^ 2) indep subG

private theorem two_sided {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Ω → ℝ} {c : ℝ≥0} {t : ℝ}
    (sg : HasSubgaussianMGF F c Q) (ht : 0 ≤ t) (hd : 0 < δ)
    (tail : c ≠ 0 → Real.exp (-t ^ 2 / (2 * c)) ≤ δ / 2) :
    1 - δ ≤ Q.real {z | |F z| ≤ t} := by
  by_cases zero : c = 0
  · rw [zero] at sg
    have e : {z | |F z| ≤ t} =ᵐ[Q] (Set.univ : Set Ω) := by
      filter_upwards [sg.ae_eq_zero_of_hasSubgaussianMGF_zero] with z hz
      simp [hz, ht]
    rw [measureReal_congr e, probReal_univ]
    linarith
  let upper := {z | t ≤ F z}
  let lower := {z | t ≤ -F z}
  let good := {z | |F z| ≤ t}
  have cover : good ∪ (upper ∪ lower) = univ := by
    apply eq_univ_of_forall
    intro z
    change |F z| ≤ t ∨ t ≤ F z ∨ t ≤ -F z
    rw [abs_le]
    by_cases h : t ≤ F z
    · exact .inr (.inl h)
    by_cases h' : t ≤ -F z
    · exact .inr (.inr h')
    exact .inl ⟨by linarith, by linarith⟩
  have up : Q.real upper ≤ δ / 2 := (sg.measure_ge_le ht).trans (tail zero)
  have low : Q.real lower ≤ δ / 2 := (sg.neg.measure_ge_le ht).trans (tail zero)
  have one := measureReal_union_le (μ := Q) good (upper ∪ lower)
  rw [cover, probReal_univ] at one
  change 1 - δ ≤ Q.real good
  linarith [measureReal_union_le (μ := Q) upper lower]

private theorem radius_tail {n : ℕ} (hn : 0 < n) (hab : a ≤ b) (hd : 0 < δ) (hd' : δ < 1)
    (hc : (n : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2 ≠ 0) :
    Real.exp (-((n : ℝ) * radius a b δ n) ^ 2 /
      (2 * ((n : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2 : ℝ≥0))) ≤ δ / 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have w : b - a ≠ 0 := by
    intro h
    simp [h] at hc
  have logpos : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have eq : -((n : ℝ) * radius a b δ n) ^ 2 /
      (2 * ((n : ℝ) * ((b - a) / 2) ^ 2)) = -Real.log (2 / δ) := by
    unfold radius
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), eq,
    Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The same finite-sample bound applies to conditional cell samples
and to prefixes of pre-generated observation streams. -/
theorem concentration_of_sum {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {s : Finset ι} {X : ι → Ω → ℝ} {μ : ℝ}
    (sg : HasSubgaussianMGF (fun z => ∑ i ∈ s, (X i z - μ))
      ((s.card : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2) Q)
    (hs : 0 < s.card) (hab : a ≤ b) (hd : 0 < δ) (hd' : δ < 1) :
    1 - δ ≤ Q.real {z | |(∑ i ∈ s, X i z) / s.card - μ| ≤ radius a b δ s.card} := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hr : 0 ≤ (s.card : ℝ) * radius a b δ s.card :=
    mul_nonneg hn.le (mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _))
  apply (two_sided sg hr hd (radius_tail hs hab hd hd')).trans
  refine measureReal_mono ?_
  intro z hz
  change |∑ i ∈ s, (X i z - μ)| ≤ _ at hz
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hz
  change |(∑ i ∈ s, X i z) / (s.card : ℝ) - μ| ≤ _
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm _ (s.card : ℝ)]
  exact hz

/-- First bound of 17.3 on any non-null pattern with at least one hit.
The zero-width case a = b is included. -/
theorem concentration (hB : MeasurableSet B) (bounds : ∀ᵐ z ∂P, z.2 ∈ Icc a b)
    (positive : iid P N (pattern B s) ≠ 0) (hs : 0 < s.card)
    (hd : 0 < δ) (hd' : δ < 1) :
    1 - δ ≤ ((iid P N)[|pattern B s]).real
      {z | |empirical B z - mean P B| ≤ radius a b δ s.card} := by
  have e : {z | |empirical B z - mean P B| ≤ radius a b δ s.card} =ᵐ[(iid P N)[|pattern B s]]
      {z | |estimate s z - mean P B| ≤ radius a b δ s.card} := by
    filter_upwards [selection_ae P s hB] with z hz
    simp only [empirical, hz]
  rw [measureReal_congr e]
  have := cond_isProbabilityMeasure positive
  obtain ⟨_, lo, hi⟩ := bounds.exists
  have hab := lo.trans hi
  simpa only [estimate] using concentration_of_sum (s := s) (μ := mean P B)
    (Q := (iid P N)[|pattern B s]) (X := fun i z => (z i).2)
    (selected_sum bounds positive) hs hab hd hd'

/-- A specified version of the conditional mean of Y given X.
The equality is only almost sure, even when the version is continuous. -/
def IsRegression (P : Measure (E × ℝ)) (m : E → ℝ) : Prop :=
  (fun z : E × ℝ => m z.1) =ᵐ[P]
    P[Prod.snd | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace E)]

theorem mean_of_regression {m : E → ℝ} (hm : IsRegression P m)
    (hy : Integrable Prod.snd P) (hB : MeasurableSet B) :
    mean P B = ∫ z, m z.1 ∂P[|cell B] := by
  have sub := measurable_iff_comap_le.mp (show Measurable (Prod.fst : E × ℝ → E) from measurable_fst)
  let G : MeasurableSpace (E × ℝ) := MeasurableSpace.comap Prod.fst inferInstance
  have meas : MeasurableSet[G] (cell B) := ⟨B, hB, rfl⟩
  have condEq : (fun z => m z.1) =ᵐ[P] P[Prod.snd | G] := hm
  rw [mean, ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
    integral_congr_ae (ae_restrict_of_ae condEq), setIntegral_condExp sub hy meas]

variable [PseudoMetricSpace E] {m : E → ℝ} {x₀ : E} {L : ℝ≥0} {h : ℝ}

/-- The bias depends on the radius of the fixed cell, not the sample size. -/
theorem bias (hm : IsRegression P m) (hy : Integrable Prod.snd P)
    (hB : MeasurableSet B) (mass : P (cell B) ≠ 0)
    (lip : LipschitzOnWith L m (insert x₀ B)) (near : ∀ x ∈ B, dist x x₀ ≤ h) :
    |mean P B - m x₀| ≤ L * h := by
  have := cond_isProbabilityMeasure mass
  have hi : Integrable (fun z => m z.1) P := integrable_condExp.congr hm.symm
  have hc : Integrable (fun z => m z.1) P[|cell B] :=
    hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr mass)
  have bound : ∀ᵐ z ∂P[|cell B], ‖m z.1 - m x₀‖ ≤ L * h := by
    refine ae_cond_of_forall_mem (measurable_fst hB) ?_
    intro z hz
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul z.1 (mem_insert_of_mem x₀ (show z.1 ∈ B from hz)) x₀ (mem_insert _ _)).trans
      (mul_le_mul_of_nonneg_left (near _ hz) L.coe_nonneg)
  have est := norm_integral_le_of_norm_le_const bound
  rw [integral_sub hc (integrable_const _), integral_const, probReal_univ, one_smul,
    Real.norm_eq_abs, mul_one] at est
  rw [mean_of_regression hm hy hB]
  exact est

/-- Theorem 17.3. Both bounds hold on a single event of conditional
probability at least 1-δ. The cell and its regression version are fixed. -/
theorem joint_confidence (bounds : ∀ᵐ z ∂P, z.2 ∈ Icc a b)
    (hB : MeasurableSet B) (mass : P (cell B) ≠ 0)
    (positive : iid P N (pattern B s) ≠ 0) (hs : 0 < s.card)
    (hd : 0 < δ) (hd' : δ < 1) (hm : IsRegression P m)
    (lip : LipschitzOnWith L m (insert x₀ B)) (near : ∀ x ∈ B, dist x x₀ ≤ h) :
    1 - δ ≤ ((iid P N)[|pattern B s]).real
      {z | |empirical B z - mean P B| ≤ radius a b δ s.card ∧
        |empirical B z - m x₀| ≤ radius a b δ s.card + L * h} := by
  have hy : Integrable Prod.snd P :=
    Integrable.of_mem_Icc a b measurable_snd.aemeasurable bounds
  have hb := bias hm hy hB mass lip near
  refine (concentration hB bounds positive hs hd hd').trans (measureReal_mono ?_)
  intro z hz
  exact ⟨hz, (abs_sub_le (empirical B z) (mean P B) (m x₀)).trans (add_le_add hz hb)⟩

end TST.CellMean
