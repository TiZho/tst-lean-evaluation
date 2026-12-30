module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Hysteresis
open scoped Classical

/-! 8.9. Count only controller decisions, excluding an imposed terminal return. -/
variable (l h : ℝ)

def next (m : Bool) (x : ℝ) : Bool :=
  if m then decide (l < x) else decide (h ≤ x)

def changes : Bool → List ℝ → ℕ
  | _, [] => 0
  | m, x::xs => (if next l h m x = m then 0 else 1) + changes (next l h m x) xs

def variation (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | y::ys => |y-x| + variation y ys

/-- Credit towards the next switch, reset to zero at each actual switch. -/
def credit (m : Bool) (x : ℝ) := if m then max 0 (h-x) else max 0 (x-l)

theorem move (m : Bool) (x y : ℝ) :
    credit l h m y ≤ credit l h m x + |y-x| := by
  have a := abs_nonneg (y-x)
  have b := le_abs_self (y-x)
  have c := neg_le_abs (y-x)
  cases m <;> simp only [credit,Bool.false_eq_true,ite_true,ite_false] <;>
    apply max_le <;> linarith [le_max_left (0:ℝ) (h-x),le_max_left (0:ℝ) (x-l),
      le_max_right (0:ℝ) (x-l),le_max_right (0:ℝ) (h-x)]

theorem charge (m : Bool) (x : ℝ) :
    (if next l h m x = m then (0:ℝ) else h-l) + credit l h (next l h m x) x ≤
      credit l h m x := by
  cases m
  · by_cases hx : h ≤ x
    · simp [next,credit,hx]
      linarith [le_max_right (0:ℝ) (x-l)]
    simp [next,hx]
  by_cases hx : l < x
  · simp [next,hx]
  have le := le_of_not_gt hx
  simp [next,credit,hx,max_eq_left (sub_nonpos.mpr le)]
  linarith [le_max_right (0:ℝ) (h-x)]

theorem amortized (m : Bool) (x : ℝ) (xs : List ℝ) :
    changes l h m xs * (h-l) ≤ credit l h m x + variation x xs := by
  induction xs generalizing x m with
  | nil => cases m <;> simp [changes,credit,variation]
  | cons y ys ih =>
    specialize ih (next l h m y) y
    have ch := charge l h m y
    have mv := move l h m x y
    rw [changes,variation,Nat.cast_add,add_mul]
    split <;> rename_i eq <;> simp [eq] at ch ih ⊢ <;> linarith

theorem bound (gap : l < h) (m : Bool) (x : ℝ) (xs : List ℝ) :
    (changes l h m (x::xs) : ℝ) * (h-l) ≤ (h-l) + variation x xs := by
  have ih := amortized l h (next l h m x) x xs
  rw [changes,Nat.cast_add,add_mul]
  have first : ((if next l h m x = m then 0 else 1 : ℕ) : ℝ) * (h-l) +
      credit l h (next l h m x) x ≤ h-l := by
    cases m
    · by_cases hx : h ≤ x
      · simp [next,credit,hx]
      simp [next,credit,hx]; constructor <;> linarith
    by_cases hx : l < x
    · simp [next,credit,hx]; constructor <;> linarith
    simp [next,credit,hx,max_eq_left (sub_nonpos.mpr (le_of_not_gt hx))]
  linarith

theorem count (gap : l < h) (m : Bool) (x : ℝ) (xs : List ℝ) :
    (changes l h m (x::xs) : ℤ) ≤ 1 + ⌊variation x xs / (h-l)⌋ := by
  rw [← sub_le_iff_le_add',Int.le_floor,le_div_iff₀ (sub_pos.mpr gap)]
  push_cast
  linarith [bound l h gap m x xs]

theorem dwell (z : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (step : ∀ i, |z (i+1)-z i| ≤ d) (i n : ℕ)
    (cross : (z i ≤ l ∧ h ≤ z (i+n)) ∨ (h ≤ z i ∧ z (i+n) ≤ l)) :
    ⌈(h-l)/d⌉ ≤ (n : ℤ) := by
  have dist (j : ℕ) : |z (i+j)-z i| ≤ j*d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Nat.add_succ]
      have h1 := abs_le.mp (step (i+j))
      have h2 := abs_le.mp ih
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Int.ceil_le,Int.cast_natCast,div_le_iff₀ hd]
  have := abs_le.mp (dist n)
  rcases cross with ⟨a,b⟩|⟨a,b⟩ <;> linarith

end TST.V10.Hysteresis
