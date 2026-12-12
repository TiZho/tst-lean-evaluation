module

public import TST.CellMean
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TST.Adaptive
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

/-- Per-option failure allowance. The zero term is zero by convention. -/
def budget (K : ℕ) (δ : ℝ) (n : ℕ) := 6 * δ / (K * π ^ 2) * (1 / (n : ℝ) ^ 2)

def radius (K : ℕ) (a b δ : ℝ) (n : ℕ) :=
  (b - a) * Real.sqrt (Real.log (K * π ^ 2 * n ^ 2 / (3 * δ)) / (2 * n))

variable {K n : ℕ} {a b δ : ℝ}

theorem budget_sum (hK : 0 < K) (δ : ℝ) : HasSum (budget K δ) (δ / K) := by
  have eq : 6 * δ / (K * π ^ 2) * (π ^ 2 / 6) = δ / K := by
    have := Real.pi_pos
    field_simp
  rw [← eq]
  exact hasSum_zeta_two.mul_left _

theorem budget_lt_one (hK : 0 < K) (hd : 0 < δ) (hd' : δ < 1) (n : ℕ) :
    budget K δ n < 1 := by
  have hs := budget_sum hK δ
  have le := hs.summable.le_tsum n (fun j _ => by unfold budget; positivity)
  rw [hs.tsum_eq] at le
  have one : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact le.trans_lt ((div_le_self hd.le one).trans_lt hd')

theorem radius_eq (hK : 0 < K) (hn : 0 < n) (hd : 0 < δ) :
    radius K a b δ n = CellMean.radius a b (budget K δ n) n := by
  have eq : 2 / budget K δ n = K * π ^ 2 * n ^ 2 / (3 * δ) := by
    have := Real.pi_pos
    unfold budget
    field_simp
    ring
  rw [CellMean.radius, eq, radius]

variable {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent draws within each fixed option, bounded almost surely
and with a common mean. No independence between options is needed. -/
structure Streams (P : Measure Ω) (a b : ℝ) (Y : I → ℕ → Ω → ℝ) (μ : I → ℝ) : Prop where
  measurable : ∀ i j, Measurable (Y i j)
  bounds : ∀ i j, ∀ᵐ ω ∂P, Y i j ω ∈ Icc a b
  independent : ∀ i, iIndepFun (Y i) P
  mean : ∀ i j, (∫ ω, Y i j ω ∂P) = μ i

def average (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ j ∈ Finset.range n, X j ω) / n

variable [IsProbabilityMeasure P] {Y : I → ℕ → Ω → ℝ} {μ : I → ℝ}
    (s : Streams P a b Y μ)

include s in
theorem mean_bounds (i : I) : μ i ∈ Icc a b := by
  have hi : Integrable (Y i 0) P := by
    refine Integrable.of_bound (s.measurable i 0).aestronglyMeasurable (|a| + |b|) ?_
    filter_upwards [s.bounds i 0] with ω hw
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hw.1, hw.2, le_abs_self b, neg_le_abs a, abs_nonneg a, abs_nonneg b]
  rw [← s.mean i 0]
  have lo := integral_mono_ae (integrable_const a) hi ((s.bounds i 0).mono fun _ h => h.1)
  have up := integral_mono_ae hi (integrable_const b) ((s.bounds i 0).mono fun _ h => h.2)
  simpa only [mem_Icc, integral_const, probReal_univ, one_smul] using And.intro lo up

include s in
theorem prefix_bound (i : I) (hn : 0 < n) (hd : 0 < δ) (hd' : δ < 1) :
    1 - δ ≤ P.real {ω | |average (Y i) n ω - μ i| ≤ CellMean.radius a b δ n} := by
  have ind : iIndepFun (fun j ω => Y i j ω - μ i) P :=
    (s.independent i).comp (fun _ x => x - μ i) (fun _ => measurable_id.sub_const _)
  have subG (j : ℕ) (_ : j ∈ Finset.range n) :
      HasSubgaussianMGF (fun ω => Y i j ω - μ i) ((‖b - a‖₊ / 2) ^ 2) P := by
    have sg := hasSubgaussianMGF_of_mem_Icc (s.measurable i j).aemeasurable (s.bounds i j)
    rw [s.mean] at sg
    exact sg
  have sg := HasSubgaussianMGF.sum_of_iIndepFun
    (c := fun _ => (‖b - a‖₊ / 2) ^ 2) ind subG
  rw [Finset.sum_const, nsmul_eq_mul] at sg
  have hab := (mean_bounds s i).1.trans (mean_bounds s i).2
  simpa only [Finset.card_range, average] using
    CellMean.concentration_of_sum (X := Y i) sg (by simpa using hn) hab hd hd'

variable [Fintype I]

def failure (a b δ : ℝ) (Y : I → ℕ → Ω → ℝ) (μ : I → ℝ) (i : I) (n : ℕ) : Set Ω :=
  if n = 0 then ∅ else
    {ω | |average (Y i) n ω - μ i| ≤ radius (Fintype.card I) a b δ n}ᶜ

omit [IsProbabilityMeasure P] in
include s in
theorem failure_measurable (δ : ℝ) (i : I) (n : ℕ) :
    MeasurableSet (failure a b δ Y μ i n) := by
  unfold failure
  split
  · exact MeasurableSet.empty
  apply MeasurableSet.compl
  have avg : Measurable (average (Y i) n) :=
    (Finset.measurable_fun_sum _ (fun j _ => s.measurable i j)).div_const _
  simp only [← Real.norm_eq_abs]
  exact measurableSet_le (avg.sub_const _).norm measurable_const

variable [Nonempty I]
include s

theorem failure_le (hd : 0 < δ) (hd' : δ < 1) (i : I) (n : ℕ) :
    P.real (failure a b δ Y μ i n) ≤ budget (Fintype.card I) δ n := by
  by_cases hn : n = 0
  · simp [hn, failure, budget]
  have pos := Nat.pos_of_ne_zero hn
  have hK : 0 < Fintype.card I := Fintype.card_pos
  have hb : 0 < budget (Fintype.card I) δ n := by unfold budget; positivity
  have h := prefix_bound s i pos hb (budget_lt_one hK hd hd' n)
  rw [← radius_eq hK pos hd] at h
  have hm := failure_measurable s δ i n
  rw [failure, ite_eq_right hn] at hm ⊢
  have good := hm.compl
  rw [compl_compl] at good
  rw [probReal_compl_eq_one_sub good]
  linarith

theorem stream_failure_le (hd : 0 < δ) (hd' : δ < 1) (i : I) :
    P.real (⋃ n, failure a b δ Y μ i n) ≤ δ / Fintype.card I := by
  have hs := budget_sum (Fintype.card_pos (α := I)) δ
  have nn (n : ℕ) : 0 ≤ budget (Fintype.card I) δ n := by unfold budget; positivity
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_iUnion_le _).trans ?_)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg nn hs.summable]
  exact tsum_le_tsum fun n =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (nn n)).mpr
      (failure_le s hd hd' i n)

/-- Theorem 21.7. One event covers all options and all positive
sample sizes. There is no deterministic bound on the number of draws. -/
theorem uniform (hd : 0 < δ) (hd' : δ < 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ P.real G ∧
      ∀ ω ∈ G, ∀ i n, 0 < n →
        |average (Y i) n ω - μ i| ≤ radius (Fintype.card I) a b δ n := by
  let bad := ⋃ i, ⋃ n, failure a b δ Y μ i n
  have hm : MeasurableSet bad :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion (failure_measurable s δ i)
  have bound : P.real bad ≤ δ := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => stream_failure_le s hd hd' i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  have prob : 1 - δ ≤ P.real badᶜ := by
    rw [probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left bound 1
  refine ⟨badᶜ, hm.compl, prob, ?_⟩
  intro ω hω i n hn
  by_contra hf
  exact hω (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, by
    rw [failure, ite_eq_right hn.ne']
    exact hf⟩⟩)

/-- Intersect the interval with the known range. At zero draws we
retain the entire range without evaluating a confidence radius. -/
def lower (a b δ : ℝ) (Y : I → ℕ → Ω → ℝ) (ω : Ω) (i : I) (n : ℕ) :=
  if n = 0 then a else
    max a (average (Y i) n ω - radius (Fintype.card I) a b δ n)

def upper (a b δ : ℝ) (Y : I → ℕ → Ω → ℝ) (ω : Ω) (i : I) (n : ℕ) :=
  if n = 0 then b else
    min b (average (Y i) n ω + radius (Fintype.card I) a b δ n)

/-- Counts may be selected on the observed path, including at a random
finite stopping time. The same measurable event works for every choice. -/
theorem adaptive_intervals (hd : 0 < δ) (hd' : δ < 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ P.real G ∧ ∀ ω ∈ G,
      ∀ (counts : Ω → ℕ → I → ℕ) (stop : Ω → ℕ) (i : I),
        μ i ∈ Icc (lower a b δ Y ω i (counts ω (stop ω) i))
          (upper a b δ Y ω i (counts ω (stop ω) i)) := by
  obtain ⟨G, hm, hp, hall⟩ := uniform s hd hd'
  refine ⟨G, hm, hp, fun ω hw counts stop i => ?_⟩
  generalize counts ω (stop ω) i = n
  have hb := mean_bounds s i
  by_cases hn : n = 0
  · simpa only [lower, upper, ite_eq_left hn] using hb
  obtain ⟨lo, hi⟩ := abs_le.mp (hall ω hw i n (Nat.pos_of_ne_zero hn))
  rw [lower, upper, ite_eq_right hn, ite_eq_right hn]
  exact ⟨max_le hb.1 (by linarith), le_min hb.2 (by linarith)⟩

omit s

omit [Fintype I] [Nonempty I] in
/-- Corollary 21.8. The comparison may use any nonempty active subset.
A strict separation supplies a witness with a strictly smaller true mean. -/
theorem eliminate {L U : I → ℝ} (valid : ∀ i, μ i ∈ Icc (L i) (U i))
    {active : Finset I} (ne : active.Nonempty) {i : I}
    (drop : active.inf' ne U < L i) :
    ∃ j ∈ active, μ j < μ i := by
  obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_inf' ne U
  rw [eq] at drop
  exact ⟨j, hj, (valid j).2.trans_lt (drop.trans_le (valid i).1)⟩

omit [Fintype I] [Nonempty I] in
/-- At each round, any number of strictly separated options may be
removed. All original minimizers survive, including ties. -/
theorem retain_minimizers {L U : ℕ → I → ℝ}
    (valid : ∀ t i, μ i ∈ Icc (L t i) (U t i))
    (active : ℕ → Finset I)
    (remove : ∀ t i, i ∈ active t → i ∉ active (t+1) →
      ∃ ne : (active t).Nonempty, (active t).inf' ne (U t) < L t i)
    {i : I} (start : i ∈ active 0) (opt : ∀ j, μ i ≤ μ j) (t : ℕ) :
    i ∈ active t := by
  induction t with
  | zero => exact start
  | succ t ih =>
    by_contra gone
    obtain ⟨ne, gap⟩ := remove t i ih gone
    obtain ⟨j, _, better⟩ := eliminate (valid t) ne gap
    exact (opt j).not_gt better

include s in
/-- The probability guarantee and the elimination rule on one event.
Neither the schedule nor the number of eliminations is fixed in advance. -/
theorem safe_elimination (hd : 0 < δ) (hd' : δ < 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ P.real G ∧ ∀ ω ∈ G,
      ∀ (counts : Ω → ℕ → I → ℕ) (active : ℕ → Finset I), active 0 = Finset.univ →
      (∀ t i, i ∈ active t → i ∉ active (t+1) →
        ∃ ne : (active t).Nonempty,
          (active t).inf' ne (fun j => upper a b δ Y ω j (counts ω t j)) <
            lower a b δ Y ω i (counts ω t i)) →
      ∀ i, (∀ j, μ i ≤ μ j) → ∀ t, i ∈ active t := by
  obtain ⟨G, hm, hp, intervals⟩ := adaptive_intervals s hd hd'
  refine ⟨G, hm, hp, fun ω hw counts active start remove i opt t => ?_⟩
  have valid (k : ℕ) (j : I) := intervals ω hw counts (fun _ => k) j
  exact retain_minimizers (L := fun k j => lower a b δ Y ω j (counts ω k j))
    (U := fun k j => upper a b δ Y ω j (counts ω k j))
    valid active remove (by rw [start]; exact Finset.mem_univ _) opt t

end TST.Adaptive
