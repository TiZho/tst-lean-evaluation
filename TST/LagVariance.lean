module

public import TST.ContractionError
public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace TST.LagVariance
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open ProbabilityTheory Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- 8.3. La stationnarité de second ordre suffit. Le dernier poids est nul. -/
theorem cumulative (X : ℕ → Ω → ℝ) (γ : ℕ → ℝ) (sq : ∀ i, MemLp (X i) 2 μ)
    (lag : ∀ i j, i ≤ j → covariance (X i) (X j) μ = γ (j-i)) (n : ℕ) :
    variance (∑ i ∈ range n, X i) μ =
      n * γ 0 + 2 * ∑ i ∈ range n, ((n : ℝ) - (i+1)) * γ (i+1) := by
  have lp (k : ℕ) : MemLp (∑ i ∈ range k, X i) 2 μ := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; exact ih.add (sq k)
  induction n with
  | zero => simp
  | succ n ih =>
    have diag : variance (X n) μ = γ 0 := by
      simpa [covariance_self (sq n).aemeasurable] using lag n n le_rfl
    have cross : covariance (∑ i ∈ range n, X i) (X n) μ = ∑ i ∈ range n, γ (i+1) := by
      rw [covariance_sum_left' (fun i _ => sq i) (sq n), ← sum_range_reflect (fun i => γ (i+1)) n]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [lag _ _ h.le, show n-i = n-1-i+1 by omega]
    rw [sum_range_succ,variance_add (lp n) (sq n),ih,cross,diag,sum_range_succ]
    push_cast
    have step (i : ℕ) : ((n : ℝ)+1-(i+1))*γ (i+1) =
        ((n : ℝ)-(i+1))*γ (i+1)+γ (i+1) := by ring
    rw [show (∑ i ∈ range n, ((n : ℝ)+1-(i+1))*γ (i+1)) =
      (∑ i ∈ range n, ((n : ℝ)-(i+1))*γ (i+1)) + ∑ i ∈ range n, γ (i+1) by
        simp_rw [step]; rw [sum_add_distrib]]
    ring

end TST.LagVariance
