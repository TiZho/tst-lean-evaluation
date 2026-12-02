module

public import TST.StockAccounting
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
namespace TST.Memory

open Set MeasureTheory NormedSpace
variable {O H U : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O] [CompleteSpace O]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- 6.7. On différencie le produit rétrograde à temps final fixé.
Les deux convolutions sont intégrées séparément dans l'espace observé. -/
theorem elimination (A : O →L[ℝ] O) (B : H →L[ℝ] O) (C : O →L[ℝ] H) (D : H →L[ℝ] H)
    (P : U →L[ℝ] O) (Q : U →L[ℝ] H) (x : ℝ → O) (y : ℝ → H) (u : ℝ → U) (t : ℝ)
    (observed : HasDerivAt x (A (x t) + B (y t) + P (u t)) t)
    (hidden : ∀ s ∈ uIcc 0 t, HasDerivAt y (C (x s) + D (y s) + Q (u s)) s)
    (ix : IntervalIntegrable (fun s => B (exp ((t - s) • D) (C (x s)))) volume 0 t)
    (iu : IntervalIntegrable (fun s => B (exp ((t - s) • D) (Q (u s)))) volume 0 t) :
    HasDerivAt x (A (x t) + P (u t) + B (exp (t • D) (y 0)) +
      (∫ s in 0..t, B (exp ((t - s) • D) (C (x s)))) +
      (∫ s in 0..t, B (exp ((t - s) • D) (Q (u s))))) t := by
  let E := fun s : ℝ => exp ((t - s) • D)
  have d (s : ℝ) : HasDerivAt E (-(E s * D)) s := by
    simpa [E, Function.comp_def] using
      (hasDerivAt_exp_smul_const D (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
  have rate (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun r => B (E r (y r))) (B (E s (C (x s))) + B (E s (Q (u s)))) s := by
    have h := B.hasFDerivAt.comp_hasDerivAt s ((d s).clm_apply (hidden s hs))
    have cancel : (-(E s * D)) (y s) + E s (C (x s) + D (y s) + Q (u s)) =
        E s (C (x s)) + E s (Q (u s)) := by
      change -E s (D (y s)) + _ = _
      rw [map_add, map_add]
      abel
    rw [cancel, map_add] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt rate (ix.add iu)
  unfold E at h
  rw [intervalIntegral.integral_add ix iu] at h
  simp only [sub_self, sub_zero, zero_smul, exp_zero] at h
  change _ = B (y t) - B (exp (t • D) (y 0)) at h
  rw [add_assoc, h]
  convert observed using 1
  abel

end TST.Memory
