module

public import TST.CutCapacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.Network
open Finset

variable {I : Type*} [Fintype I]

def cost (q : I → ℝ) (W : I → I → ℝ) (s : ℝ) (u : I → ℝ) (i : I) :=
  s * q i / u i + ∑ j, W i j * u j

def weighted (w b : I → ℝ) := ∑ i, w i * b i

def mass (w q u : I → ℝ) := ∑ i, w i * q i / u i

def gap (w q u v : I → ℝ) :=
  ∑ i, w i * q i / u i * (1 - u i / v i) ^ 2

/-- Equation (3) of note 02. Kept separate from existence of the weights. -/
def Stationary (w q : I → ℝ) (W : I → I → ℝ) (c : ℝ) (v : I → ℝ) : Prop :=
  ∀ j, (∑ i, w i * W i j) = w j * (c * q j / (v j) ^ 2)

def feasible (q : I → ℝ) (W : I → I → ℝ) (b : I → ℝ) (s : ℝ) : Prop :=
  ∃ u, (∀ i, 0 < u i) ∧ cost q W s u ≤ b

variable {w q b u v : I → ℝ} {W : I → I → ℝ} {c s : ℝ}

theorem weighted_cost (stat : Stationary w q W c v) (s : ℝ) (u : I → ℝ) :
    weighted w (cost q W s u) =
      ∑ i, (w i * (s * q i / u i) + w i * (c * q i / (v i)^2) * u i) := by
  simp only [weighted, cost, mul_add, sum_add_distrib, mul_sum, ← mul_assoc]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, stat j]

/-- Joint remainder formula. The critical level need not have been
identified by a limit, and the proposed announcement need not be saturated. -/
theorem weighted_difference (stat : Stationary w q W c v)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (s : ℝ) :
    weighted w (cost q W s u) - weighted w (cost q W c v) =
      (s - c) * mass w q u + c * gap w q u v := by
  rw [weighted_cost stat, weighted_cost stat, ← sum_sub_distrib]
  unfold mass gap
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ui := (hu i).ne'
  have vi := (hv i).ne'
  field_simp
  ring

theorem gap_nonneg (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (v : I → ℝ) : 0 ≤ gap w q u v :=
  sum_nonneg fun i _ =>
    mul_nonneg (div_pos (mul_pos (hw i) (hq i)) (hu i)).le (sq_nonneg _)

theorem gap_zero_iff (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    gap w q u v = 0 ↔ u = v := by
  have pos (i) := div_pos (mul_pos (hw i) (hq i)) (hu i)
  unfold gap
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))]
  constructor
  · intro zero
    funext i
    have e := (mul_eq_zero.mp (zero i (mem_univ i))).resolve_left (pos i).ne'
    exact (div_eq_one_iff_eq (hv i).ne').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp e)).symm
  · rintro rfl i _
    simp [(hv i).ne']

variable [Nonempty I]

theorem mass_pos (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hu : ∀ i, 0 < u i) : 0 < mass w q u :=
  sum_pos (fun i _ => div_pos (mul_pos (hw i) (hq i)) (hu i)) univ_nonempty

/-- Note 02, theorem 3, equation (4), for any pair of saturated balances. -/
theorem relative_gap (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) (hc : 0 < c)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (stat : Stationary w q W c v)
    (base : cost q W c v = b) (other : cost q W s u = b) :
    1 - s / c = gap w q u v / mass w q u := by
  have eq := weighted_difference stat hu hv s
  rw [base, other, sub_self] at eq
  apply (eq_div_iff (mass_pos hw hq hu).ne').mpr
  field_simp
  linarith

/-- Even an unsaturated feasible proposal cannot exceed the certified charge. -/
theorem charge_max (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) (hc : 0 < c)
    (hv : ∀ i, 0 < v i) (stat : Stationary w q W c v) (base : cost q W c v = b) :
    IsGreatest {s | feasible q W b s} c := by
  refine ⟨⟨v, hv, base.le⟩, ?_⟩
  rintro s ⟨u, hu, bound⟩
  have le : weighted w (cost q W s u) ≤ weighted w (cost q W c v) := by
    rw [base]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i).le
  have eq := weighted_difference stat hu hv s
  by_contra! gt
  have strict := mul_pos (sub_pos.mpr gt) (mass_pos hw hq hu)
  linarith [mul_nonneg hc.le (gap_nonneg hw hq hu v)]

omit [Nonempty I] in
/-- At the certified maximum all feasible announcements coincide. -/
theorem unique_critical (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i) (hc : 0 < c)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (stat : Stationary w q W c v)
    (bound : cost q W c u ≤ cost q W c v) : u = v := by
  have le : weighted w (cost q W c u) ≤ weighted w (cost q W c v) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i).le
  have eq := weighted_difference stat hu hv c
  rw [sub_self, zero_mul, zero_add] at eq
  apply (gap_zero_iff hw hq hu hv).mp
  exact le_antisymm (le_of_mul_le_mul_left (by rw [← eq, mul_zero]; exact sub_nonpos.mpr le)
    hc) (gap_nonneg hw hq hu v)

end TST.V10.Network
