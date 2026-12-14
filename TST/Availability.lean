module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Thermal
open Finset

variable {ι : Type*} [Fintype ι] {E S : ℝ → ℝ} {Q T : ι → ℝ} {t T₀ W σ : ℝ}

/-- The rates are instantaneous. Heat is positive inward and work positive outward. -/
structure ClosedBalance (E S : ℝ → ℝ) (Q T : ι → ℝ) (t W σ : ℝ) : Prop where
  positive : ∀ i, 0 < T i
  production : 0 ≤ σ
  energy : HasDerivAt E ((∑ i, Q i) - W) t
  entropy : HasDerivAt S ((∑ i, Q i / T i) + σ) t

def supply (T₀ : ℝ) (Q T : ι → ℝ) (W : ℝ) :=
  (∑ i, (1 - T₀ / T i) * Q i) - W

/-- 42.2. The reference temperature and the additive reference are constant. -/
theorem availability (h : ClosedBalance E S Q T t W σ) (T₀ C : ℝ) :
    HasDerivAt (fun s => E s - T₀ * S s + C) (supply T₀ Q T W - T₀ * σ) t := by
  apply ((h.energy.sub (h.entropy.const_mul T₀)).add_const C).congr_deriv
  have split : (∑ i, (1 - T₀ / T i) * Q i) =
      (∑ i, Q i) - T₀ * ∑ i, Q i / T i := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [supply, split]
  ring

/-- The gap to the supply is exactly the destroyed availability. -/
theorem destruction (h : ClosedBalance E S Q T t W σ) (pos : 0 < T₀) (C : ℝ) :
    let rate := deriv (fun s => E s - T₀ * S s + C) t
    rate ≤ supply T₀ Q T W ∧ (rate = supply T₀ Q T W ↔ σ = 0) := by
  dsimp only
  rw [(availability h T₀ C).deriv]
  exact ⟨sub_le_self _ (mul_nonneg pos.le h.production), by simp [pos.ne']⟩

theorem single_bath (h : ClosedBalance E S Q T t W σ) (pos : 0 < T₀)
    (bath : ∀ i, T i = T₀) (C : ℝ) :
    deriv (fun s => E s - T₀ * S s + C) t ≤ -W := by
  simpa [supply, bath, pos.ne'] using (destruction h pos C).1

end TST.Thermal
