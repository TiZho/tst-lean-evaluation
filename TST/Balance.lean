module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace TST.Balance

/-- Volumes non négatifs d'un même canal sur une même fenêtre et bilan complet. -/
structure Window where
  input : ℝ
  resolved : ℝ
  delta : ℝ
  input_nonneg : 0 ≤ input
  resolved_nonneg : 0 ≤ resolved
  balance : delta = input - resolved

/-- Les trois lectures de la définition 2.3. -/
inductive Ratio where
  | finite (value : ℝ)
  | posInfinity
  | inactive

noncomputable def Window.ratio (w : Window) : Ratio :=
  if 0 < w.resolved then .finite (w.input / w.resolved)
  else if w.input = 0 then .inactive else .posInfinity

theorem finite_ratio (w : Window) (h : 0 < w.resolved) :
    w.ratio = .finite (w.input / w.resolved) := by simp [Window.ratio, h]

/-- Lemme 2.4. Identité d'accumulation dans le cas fini. -/
theorem accumulation (w : Window) (h : 0 < w.resolved) :
    w.delta = (w.input / w.resolved - 1) * w.resolved := by
  rw [sub_mul, div_mul_cancel₀ _ h.ne', one_mul, w.balance]

theorem accumulation_signs (w : Window) (h : 0 < w.resolved) :
    (1 < w.input / w.resolved ↔ 0 < w.delta) ∧
    (w.input / w.resolved = 1 ↔ w.delta = 0) ∧
    (w.input / w.resolved < 1 ↔ w.delta < 0) := by
  rw [w.balance, one_lt_div h, div_eq_iff h.ne', one_mul, div_lt_one h,
    sub_pos, sub_eq_zero, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Le bilan direct conserve son sens dans les deux cas de dénominateur nul. -/
theorem zero_resolution (w : Window) (h : w.resolved = 0) :
    w.delta = w.input ∧
    (w.ratio = .inactive ↔ w.input = 0) ∧
    (w.ratio = .posInfinity ↔ 0 < w.input) := by
  constructor
  · simp [w.balance, h]
  · by_cases hi : w.input = 0
    · simp [Window.ratio, h, hi]
    · have hp : 0 < w.input := lt_of_le_of_ne w.input_nonneg (Ne.symm hi)
      simp [Window.ratio, h, hi, hp]

end TST.Balance
