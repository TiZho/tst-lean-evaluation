module

public import TST.V10.Rupture
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Network

def cross (h k : ℝ) : Fin 2 → Fin 2 → ℝ := ![![0, h], ![k, 0]]

variable {A B h k p l : ℝ}

/-- The critical weights (B,A) are explicit. No spectral assumption.
Here x and y denote the square roots of the two cross-weighted stocks. -/
theorem loop_max_aux (ha : 0 < A) (hb : 0 < B) (hh : 0 < h) (hk : 0 < k)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsGreatest {s | feasible ![x^2/k, y^2/h] (cross h k) ![A, B] s}
      (A*B/(x+y)^2) := by
  have pos := add_pos hx hy
  apply charge_max (w := ![B, A]) (v := ![B*x/(k*(x+y)), A*y/(h*(x+y))])
  · intro i
    fin_cases i
    · exact hb
    · exact ha
  · intro i
    fin_cases i
    · exact div_pos (pow_pos hx 2) hk
    · exact div_pos (pow_pos hy 2) hh
  · exact div_pos (mul_pos ha hb) (pow_pos pos 2)
  · intro i
    fin_cases i
    · exact div_pos (mul_pos hb hx) (mul_pos hk pos)
    · exact div_pos (mul_pos ha hy) (mul_pos hh pos)
  · intro j
    fin_cases j <;> norm_num [cross, Fin.sum_univ_two] <;> field_simp
  · funext i
    fin_cases i <;> norm_num [cost, cross, Fin.sum_univ_two] <;> field_simp
    ring

/-- Note 02, p. 7. Exact greatest feasible common multiplier for arbitrary
positive capacities A,B, feedback h,k and stocks p,l. -/
theorem loop_max (ha : 0 < A) (hb : 0 < B) (hh : 0 < h) (hk : 0 < k)
    (hp : 0 < p) (hl : 0 < l) :
    IsGreatest {s | feasible ![p, l] (cross h k) ![A, B] s}
      (A*B/(Real.sqrt (k*p) + Real.sqrt (h*l))^2) := by
  have a := mul_pos hk hp
  have b := mul_pos hh hl
  have best := loop_max_aux ha hb hh hk (Real.sqrt_pos.mpr a) (Real.sqrt_pos.mpr b)
  rw [Real.sq_sqrt a.le, Real.sq_sqrt b.le, mul_div_cancel_left₀ _ hk.ne',
    mul_div_cancel_left₀ _ hh.ne'] at best
  exact best

/-- Equation (9) for feasibility with unit load, including the boundary. -/
theorem loop_iff (ha : 0 < A) (hb : 0 < B) (hh : 0 < h) (hk : 0 < k)
    (hp : 0 < p) (hl : 0 < l) :
    feasible ![p, l] (cross h k) ![A, B] 1 ↔
      (Real.sqrt (k*p) + Real.sqrt (h*l))^2 ≤ A*B := by
  have best := loop_max ha hb hh hk hp hl
  have den := pow_pos (add_pos (Real.sqrt_pos.mpr (mul_pos hk hp))
    (Real.sqrt_pos.mpr (mul_pos hh hl))) 2
  rw [← one_le_div den]
  refine ⟨fun f => best.2 f, ?_⟩
  intro le
  obtain ⟨u, hu, bound⟩ := best.1
  refine ⟨u, hu, fun i => le_trans ?_ (bound i)⟩
  have nn : 0 ≤ (![p,l] : Fin 2 → ℝ) i := by
    fin_cases i
    · exact hp.le
    · exact hl.le
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right le nn) (hu i).le) _

end TST.V10.TwoSites
