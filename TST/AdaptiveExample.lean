module

public import TST.Adaptive
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Chapter24
open Real

/-- Compare π to 25/8 in both directions using log x ≤ x - 1. -/
private theorem log_pi_bounds : 1.14470 < log π ∧ log π < 1.14475 := by
  let c : ℝ := 5^2 / 2^3
  have hc : 0 < c := by unfold c; norm_num
  have lc : log c = 2 * log 5 - 3 * log 2 := by
    unfold c
    rw [log_div (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  have l := log_le_sub_one_of_pos (div_pos hc pi_pos)
  have u := log_le_sub_one_of_pos (div_pos pi_pos hc)
  rw [log_div hc.ne' pi_pos.ne', lc] at l
  rw [log_div pi_pos.ne' hc.ne', lc] at u
  have low : c / π < 0.99473 := by
    rw [div_lt_iff₀ pi_pos]
    unfold c
    linarith [pi_gt_d6]
  have high : π / c < 1.00531 := by
    rw [div_lt_iff₀ hc]
    unfold c
    linarith [pi_lt_d6]
  constructor <;> linarith [log_five_gt_d9, log_five_lt_d9, log_two_gt_d9, log_two_lt_d9]

/-- §24.4. Two options, observations in [0,1], error budget 5%. -/
def width (n : ℕ) := Adaptive.radius 2 0 1 0.05 n

private theorem width_eq (n k : ℕ) (hn : (n : ℝ) = (2*5:ℝ)^k) :
    width n = sqrt (((3 * log 2 + log 5) + 2 * log π +
      (k:ℝ) * 2 * (log 2 + log 5) - log 3) / (2 * n)) := by
  unfold width Adaptive.radius
  rw [sub_zero, one_mul]
  congr 2
  rw [show (↑(2:ℕ) * π ^ 2 * (n:ℝ)^2 / (3 * 0.05)) =
      (2^3 * 5) * π^2 * (2*5:ℝ)^(k*2) / 3 by rw [hn, pow_mul]; push_cast; ring]
  rw [log_div (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_mul (by norm_num) (by norm_num)]
  push_cast
  ring

theorem width_ten : 0.68865 < width 10 ∧ width 10 < 0.68875 := by
  rw [width_eq 10 1 (by norm_num)]
  push_cast
  rw [lt_sqrt (by norm_num), sqrt_lt' (by norm_num)]
  constructor <;> linarith [log_pi_bounds.1, log_pi_bounds.2, log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem width_thousand : 0.09665 < width 1000 ∧ width 1000 < 0.09675 := by
  rw [width_eq 1000 3 (by norm_num)]
  push_cast
  rw [lt_sqrt (by norm_num), sqrt_lt' (by norm_num)]
  constructor <;> linarith [log_pi_bounds.1, log_pi_bounds.2, log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem separation : 0.2 + width 1000 < 0.5 - width 1000 ∧
    ¬ (0.2 + width 10 < 0.5 - width 10) := by
  constructor <;> linarith [width_ten.1, width_thousand.2]

/-- Elimination for cost minimisation, conditional on simultaneous coverage. -/
theorem eliminate_second {a b : ℝ} (ha : |a - 0.2| ≤ width 1000)
    (hb : |b - 0.5| ≤ width 1000) : a < b := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, separation.1]

/-- With ten samples the intervals even allow the opposite ranking. -/
theorem reverse_possible : ∃ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧
    |a - 0.2| ≤ width 10 ∧ |b - 0.5| ≤ width 10 ∧ b < a := by
  refine ⟨0.5, 0.2, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [width_ten.1]

open MeasureTheory Adaptive

/-- The probability applies to the event on which the implication holds. -/
theorem covered_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Bool → ℕ → Ω → ℝ} {μ : Bool → ℝ}
    (s : Streams P 0 1 Y μ) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0.95 ≤ P.real G ∧
      ∀ ω ∈ G, average (Y false) 1000 ω = 0.2 →
        average (Y true) 1000 ω = 0.5 → μ false < μ true := by
  obtain ⟨G, hm, hp, hall⟩ := Adaptive.uniform s (δ := 0.05) (by norm_num) (by norm_num)
  refine ⟨G, hm, by linarith, fun ω hw ha hb => ?_⟩
  apply eliminate_second
  · rw [abs_sub_comm, ← ha]
    simpa only [Fintype.card_bool, width] using hall ω hw false 1000 (by decide)
  · rw [abs_sub_comm, ← hb]
    simpa only [Fintype.card_bool, width] using hall ω hw true 1000 (by decide)

end TST.Chapter24
