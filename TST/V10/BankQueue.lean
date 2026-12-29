module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank

/-- Variant with divisible batches. Only reconciled instructions leave
the stock, and old work is carried over across windows. -/
def served (q v : ℝ) := min (q+1200) (7*v)
def carry (q v : ℝ) := q+1200-served q v

theorem balance {q i r : ℝ} (pos : 0 < r) :
    (q+i-r)-q = (i/r-1)*r := by
  rw [sub_mul,div_mul_cancel₀ _ pos.ne']
  linarith

theorem carry_eq (q v : ℝ) : carry q v = max 0 (q+1200-7*v) := by
  unfold carry served
  rcases le_total (q+1200) (7*v) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

def repeated (v q : ℝ) : ℕ → ℝ
  | 0 => q
  | n+1 => carry (repeated v q n) v

theorem overload (n : ℕ) :
    repeated 150 0 n = 150*n ∧ 1200/served (repeated 150 0 n) 150 = 8/7 := by
  have eq : repeated 150 0 n = 150*n := by
    induction n with
    | zero => norm_num [repeated]
    | succ n ih =>
      rw [repeated,carry_eq,ih,Nat.cast_succ,max_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
      linarith
  refine ⟨eq,?_⟩
  rw [eq,served,min_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
  norm_num

theorem balanced_rate {q : ℝ} (hq : 0 ≤ q) :
    carry q (1200/7) = q ∧ 1200/served q (1200/7) = 1 := by
  rw [carry_eq,max_eq_right (by linarith),served,min_eq_right (by linarith)]
  constructor <;> norm_num

theorem recovery (n : ℕ) :
    repeated 200 600 n = max 0 (600-200*(n:ℝ)) := by
  induction n with
  | zero => norm_num [repeated]
  | succ n ih =>
    rw [repeated,carry_eq,ih,Nat.cast_succ]
    simp only [max_def]
    split_ifs <;> linarith

theorem clears :
    repeated 150 0 4 = 600 ∧
    IsLeast {n | repeated 200 600 n = 0} 3 ∧
    ∀ n : ℕ, n < 3 → 1200/served (repeated 200 600 n) 200 = 6/7 := by
  refine ⟨by rw [(overload 4).1]; norm_num,⟨?_,?_⟩,?_⟩
  · change repeated 200 600 3 = 0
    norm_num [recovery]
  · intro n hn
    by_contra! h
    change repeated 200 600 n = 0 at hn
    have le : (n : ℝ) < 3 := by exact_mod_cast h
    rw [recovery] at hn
    linarith [le_max_right (0:ℝ) (600-200*(n:ℝ))]
  · intro n hn
    have le : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    rw [recovery,served,min_eq_right (by linarith [le_max_right (0:ℝ) (600-200*(n:ℝ))])]
    norm_num

end TST.V10.Bank
