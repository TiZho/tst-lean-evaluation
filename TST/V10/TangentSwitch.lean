module

public import TST.V10.Loop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Finset
open scoped Classical

open Network

def mode (β t r : ℝ) :=
  feasible ![36,16] (cross β β) ![10+t+r,10-t+r] 1

theorem mode_iff {t r β : ℝ} (ha : 0 < 10+t+r) (hb : 0 < 10-t+r) (h : 0 < β) :
    mode β t r ↔ 100*β ≤ (10+r)^2-t^2 := by
  rw [mode,loop_iff ha hb h h (by norm_num) (by norm_num)]
  have a : Real.sqrt (β*36) = Real.sqrt β * 6 := by
    rw [Real.sqrt_mul h.le,show (36:ℝ) = 6^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have b : Real.sqrt (β*16) = Real.sqrt β * 4 := by
    rw [Real.sqrt_mul h.le,show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [a,b]
  constructor <;> intro <;> nlinarith [Real.sq_sqrt h.le]

theorem switch_iff_budget {t z : ℝ} (ha : 0 < 10+t) (hb : 0 < 10-t) :
    (mode 1 t 0 ∧ 1 ≤ z ∨ mode (81/100) t 0 ∧ 3 ≤ z) ↔
      (t = 0 ∧ 1 ≤ z ∨ t^2 ≤ 19 ∧ 3 ≤ z) := by
  rw [mode_iff (by simpa using ha) (by simpa using hb) (by norm_num),
    mode_iff (by simpa using ha) (by simpa using hb) (by norm_num)]
  have first : 100*(1:ℝ) ≤ (10+0)^2-t^2 ↔ t = 0 := by
    constructor
    · intro h
      nlinarith [sq_nonneg t]
    · rintro rfl
      norm_num
  have second : 100*(81/100:ℝ) ≤ (10+0)^2-t^2 ↔ t^2 ≤ 19 := by
    constructor <;> intro <;> linarith
  rw [first,second]

theorem uniform_reinforcement {t r : ℝ} (ha : 0 < 10+t) (hb : 0 < 10-t) (hr : 0 ≤ r) :
    (mode 1 t r ↔ Real.sqrt (100+t^2)-10 ≤ r) ∧
    Real.sqrt (100+t^2)-10 = t^2/(Real.sqrt (100+t^2)+10) := by
  constructor
  · rw [mode_iff (by linarith) (by linarith) (by norm_num),sub_le_iff_le_add,Real.sqrt_le_iff]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨_,h⟩
      nlinarith
  · rw [eq_div_iff (by linarith [Real.sqrt_nonneg (100+t^2)] : Real.sqrt (100+t^2)+10 ≠ 0)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 100+t^2 by nlinarith)]

end TST.V10.TwoSites
