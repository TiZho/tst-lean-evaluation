module

public import TST.LayerGain

@[expose] public section
noncomputable section
namespace TST.Architecture
open Finset
open scoped NNReal

variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
  {f : ∀ i, E i → E (i+1)} {D : ∀ i, Set (E i)} {g : ℕ → ℝ≥0}

/-- 42.3. Only the two actual inputs to each layer must belong to its domain. -/
theorem forward_perturbation {x y : E 0} (L : ℕ)
    (lip : ∀ i < L, LipschitzOnWith (g i) (f i) (D i))
    (nominal : ∀ i < L, forward f i x ∈ D i)
    (perturbed : ∀ i < L, forward f i y ∈ D i) :
    ‖forward f L y - forward f L x‖ ≤ (∏ i ∈ range L, (g i : ℝ)) * ‖y - x‖ := by
  induction L with
  | zero => simp [forward]
  | succ n ih =>
    have step := (lip n (Nat.lt_succ_self _)).norm_sub_le
      (perturbed n (Nat.lt_succ_self _)) (nominal n (Nat.lt_succ_self _))
    have prev := ih (fun i hi => lip i (Nat.lt_succ_of_lt hi))
      (fun i hi => nominal i (Nat.lt_succ_of_lt hi))
      (fun i hi => perturbed i (Nat.lt_succ_of_lt hi))
    rw [prod_range_succ, mul_comm _ (g n : ℝ), mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left prev (g n).coe_nonneg)

/-- A skip connection uses the same norm on both branches. -/
theorem residual_gain {X : Type*} [NormedAddCommGroup X] {u : X → X}
    {s : Set X} {K : ℝ≥0} (h : LipschitzOnWith K u s) :
    LipschitzOnWith (1 + K) (fun x => x + u x) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (h.norm_sub_le hx hy))

end TST.Architecture
