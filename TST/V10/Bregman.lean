module

public import TST.V10.Rupture
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.Network
open Finset Filter Set

variable {I : Type*} [Fintype I] {w b a : I → ℝ}

/-- The right derivative at a supported point is nonnegative and bounded
by the chord slope. Only the segment joining the two announcements matters. -/
theorem slope_bounds {F : ℝ → ℝ} {d : ℝ} (der : HasDerivAt F d 0)
    (low : ∀ t ∈ Ioc (0 : ℝ) 1, F 0 ≤ F t)
    (chord : ∀ t ∈ Ioc (0 : ℝ) 1, F t ≤ (1-t) * F 0 + t * F 1) :
    0 ≤ d ∧ d ≤ F 1 - F 0 := by
  have lim := der.tendsto_slope_zero_right
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    simp only [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (low t ht))
  · apply le_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    simp only [zero_add, smul_eq_mul]
    apply (inv_mul_le_iff₀ ht.1).mpr
    linarith only [chord t ht]

/-- Note 02A, theorem A along any feasible segment. H t is the vector
of critical costs at (1-t)u* + t u, and a is the cost at the proposed
charge and u. Support is an input, not a separation theorem. -/
theorem bregman_balance {H : ℝ → I → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (base : H 0 ≤ b) (candidate : a ≤ b)
    (support : ∀ t ∈ Icc (0 : ℝ) 1, weighted w b ≤ weighted w (H t))
    (convex : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i, H t i ≤ (1-t) * H 0 i + t * H 1 i)
    (der : HasDerivAt (fun t => weighted w (H t)) d 0) :
    let D := weighted w (H 1) - weighted w (H 0) - d
    let slack := weighted w b - weighted w a
    weighted w (H 1) - weighted w a = D + d + slack ∧
      0 ≤ D ∧ 0 ≤ d ∧ 0 ≤ slack ∧
      (weighted w (H 1) - weighted w a = D ↔ d = 0 ∧ slack = 0) := by
  have mono {x y : I → ℝ} (le : x ≤ y) : weighted w x ≤ weighted w y :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)
  have contact := le_antisymm (mono base) (support 0 ⟨le_rfl, zero_le_one⟩)
  have bounds := slope_bounds der
    (fun t ht => contact.trans_le (support t ⟨ht.1.le, ht.2⟩)) (by
      intro t ht
      simp only [weighted, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have le := mul_le_mul_of_nonneg_left (convex t ht i) (hw i)
      linarith only [le])
  have slack := sub_nonneg.mpr (mono candidate)
  dsimp only
  refine ⟨by linarith, sub_nonneg.mpr bounds.2, bounds.1, slack, ?_⟩
  constructor
  · intro eq
    constructor <;> linarith [bounds.1]
  · rintro ⟨rfl, _⟩
    linarith

end TST.V10.Network
