module

public import TST.V10.BlockPrices
public import TST.V10.ThermalDeadline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Workshop
open Finset
open scoped Classical

/-! The prices of the protocols are derived from thermal feasibility.
Only zero or one reusable cycle may be abandoned. With two completed
cycles, the full diagnostic has already been purchased. -/
open Block Thermal

def options (alarm : ℕ) (partialWork : Bool) : Menu := fun i m c h =>
  (forced workshop i m c h ∧ Safe true 80 72 1 2 1 10 3) ∨
  (m = false ∧ h = 0 ∧ Safe false 80 66 1 2 1 10 3 ∧
   ∃ w : ℕ, w ≤ alarm ∧ w ≤ 1 ∧ (w = 0 ∨ partialWork = true) ∧
     c = 1 + 2 * w ∧ Safe true 80 72 1 2 1 10 (((alarm-w : ℕ) : ℝ)+2+1))

theorem protocol (a : ℕ) (p : Bool) (i : ℕ) (m : Bool) (c h : ℝ) :
    options a p i m c h ↔ forced workshop i m c h ∨
      (m = false ∧ h = 0 ∧ ((a ≤ 1 ∧ c = 1) ∨
        (1 ≤ a ∧ a ≤ 2 ∧ p = true ∧ c = 3))) := by
  have cold := ((band 66).1).mpr (by norm_num)
  have hot := ((band 72).2.1).mpr (by norm_num)
  simp only [options,hot,cold,and_true,true_and]
  apply or_congr_right
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,wa,hw,ok,hc,service⟩
    have le := (critical (a-w)).1.mp service
    rcases (show w = 0 ∨ w = 1 by omega) with rfl|rfl
    · exact Or.inl ⟨by omega,by simpa using hc⟩
    exact Or.inr ⟨wa,by omega,ok.resolve_left (by decide),by norm_num at hc; exact hc⟩
  rintro (⟨ha,rfl⟩|⟨lo,hi,hp,rfl⟩)
  · exact ⟨0,by omega,by omega,Or.inl rfl,by norm_num,(critical (a-0)).1.mpr (by omega)⟩
  exact ⟨1,lo,le_rfl,Or.inr hp,by norm_num,(critical (a-1)).1.mpr (by omega)⟩

theorem signal_prices :
    IsLeast (budgets workshop 10 (options 1 false) 8) 22 ∧
    IsLeast (budgets workshop 10 (options 2 true) 8) 38 ∧
    IsLeast (budgets workshop 10 (options 2 false) 8) 50 := by
  have early : options 1 false = ready workshop 0 := by
    funext i m c h
    rw [propext (protocol ..)]
    norm_num [forced,ready,workshop,and_comm,and_assoc,and_left_comm]
  have late : options 2 true = ready workshop 2 := by
    funext i m c h
    rw [propext (protocol ..)]
    norm_num [forced,ready,workshop,and_comm,and_assoc,and_left_comm]
  have alone : options 2 false = forced workshop := by
    funext i m c h
    rw [propext (protocol ..)]
    norm_num
  rw [early,late,alone]
  exact ⟨ten_lots.1,ten_lots.2.1,ten_lots.2.2.1⟩

end TST.V10.Workshop
