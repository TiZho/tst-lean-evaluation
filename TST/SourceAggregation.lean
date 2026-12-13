module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Replication
open Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ} {v m : ℝ}

/-- The observable is the volume per source on one fixed time window. -/
def average (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  (n : ℝ)⁻¹ • ∑ i, X i

def crossTerms (X : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∑ i, ∑ j, if i < j then covariance (X i) (X j) μ else 0

omit [IsProbabilityMeasure μ] in
theorem average_memLp (sq : ∀ i, MemLp (X i) 2 μ) : MemLp (average X) 2 μ :=
  (memLp_finsetSum' univ (fun i _ => sq i)).const_smul _

theorem average_mean (hn : 0 < n) (sq : ∀ i, MemLp (X i) 2 μ)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = m) : ∫ ω, average X ω ∂μ = m := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [average, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (sq i).integrable (by norm_num))]
  simp [mean, nsmul_eq_mul, pos.ne']

/-- Split the covariance matrix into the diagonal and two equal triangular sums. -/
theorem sum_variance (sq : ∀ i, MemLp (X i) 2 μ)
    (common : ∀ i, variance (X i) μ = v) :
    variance (∑ i, X i) μ = n * v + 2 * crossTerms X μ := by
  let upper (i j : Fin n) := if i < j then covariance (X i) (X j) μ else 0
  have entry (i j : Fin n) : covariance (X i) (X j) μ =
      (if i = j then v else 0) + upper i j + upper j i := by
    rcases lt_trichotomy i j with lt | eq | gt
    · simp [upper, lt, lt.ne, lt.not_gt]
    · subst j
      simp [upper, covariance_self (sq i).aemeasurable, common]
    · simp [upper, gt, gt.ne', gt.not_gt, covariance_comm (X i) (X j)]
  have transpose : (∑ i, ∑ j, upper j i) = ∑ i, ∑ j, upper i j := sum_comm
  rw [variance_sum sq]
  simp_rw [entry, sum_add_distrib]
  rw [transpose]
  have diag : (∑ i : Fin n, ∑ j, if i = j then v else 0) = (n : ℝ) * v := by
    simp [nsmul_eq_mul]
  rw [diag, two_mul, add_assoc]
  rfl

/-- 33.2. The variance formula itself does not require the means to agree. -/
theorem average_variance (hn : 0 < n) (sq : ∀ i, MemLp (X i) 2 μ)
    (common : ∀ i, variance (X i) μ = v) :
    variance (average X) μ = v / n + 2 / (n : ℝ)^2 * crossTerms X μ := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [average, variance_smul, sum_variance sq common]
  field_simp

theorem independent_variance (hn : 0 < n) (sq : ∀ i, MemLp (X i) 2 μ)
    (common : ∀ i, variance (X i) μ = v)
    (indep : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    variance (average X) μ = v / n := by
  have zero : crossTerms X μ = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    next lt => exact (indep lt.ne).covariance_eq_zero (sq i) (sq j)
    next => rfl
  rw [average_variance hn sq common, zero, mul_zero, add_zero]

omit [IsProbabilityMeasure μ] in
theorem synchronized (hn : 0 < n) {Y : Ω → ℝ} (sync : ∀ i, X i =ᵐ[μ] Y) :
    average X =ᵐ[μ] Y ∧ variance (average X) μ = variance Y μ := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq : average X =ᵐ[μ] Y := by
    filter_upwards [Filter.eventually_all.mpr sync] with ω h
    simp [average, Finset.sum_apply, h, nsmul_eq_mul, pos.ne']
  exact ⟨eq, variance_congr eq⟩

/-- Strictly positive variance and at least two independent sources separate
their normalized sum in law from a synchronized copy, despite equal means. -/
theorem different_laws (hn : 1 < n) (sq : ∀ i, MemLp (X i) 2 μ)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = m) (common : ∀ i, variance (X i) μ = v)
    (indep : Pairwise fun i j => IndepFun (X i) (X j) μ) (pos : 0 < v) (i : Fin n) :
    (∫ ω, average X ω ∂μ) = (∫ ω, X i ω ∂μ) ∧ ¬ IdentDistrib (average X) (X i) μ μ := by
  have hn' := Nat.zero_lt_one.trans hn
  refine ⟨(average_mean hn' sq mean).trans (mean i).symm, fun same => ?_⟩
  have eq := same.variance_eq
  rw [independent_variance hn' sq common indep, common] at eq
  exact (div_lt_self pos (show 1 < (n : ℝ) by exact_mod_cast hn)).ne eq

theorem window_chebyshev (hn : 0 < n) (sq : ∀ i, MemLp (X i) 2 μ)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = m) (common : ∀ i, variance (X i) μ = v)
    (indep : Pairwise fun i j => IndepFun (X i) (X j) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ {ω | δ ≤ |average X ω - m|} ≤ ENNReal.ofReal (v / (n * δ^2)) := by
  have bound := meas_ge_le_variance_div_sq (average_memLp sq) hδ
  rw [average_mean hn sq mean, independent_variance hn sq common indep] at bound
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using bound

end TST.Replication
