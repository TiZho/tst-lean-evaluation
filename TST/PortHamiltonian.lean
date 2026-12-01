module

public import TST.StockAccounting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

namespace TST.PortHamiltonian

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

def Skew (J : E →L[ℝ] E) : Prop := ∀ v w, ⟪v, J w⟫ = -⟪J v, w⟫

theorem internal_power_zero {J : E →L[ℝ] E} (h : Skew J) (v : E) :
    ⟪v, J v⟫ = 0 := by
  have eq := h v v
  linarith [real_inner_comm (J v) v]

/-- 3.1. Les opérateurs sont évalués à l'état courant de la trajectoire. -/
theorem storage_identity [CompleteSpace E] [CompleteSpace U] {x : ℝ → E} {t : ℝ}
    {H : E → ℝ} {τ : E} (J R : E →L[ℝ] E) (G : U →L[ℝ] E) (u : U)
    (skew : Skew J) (positive : ∀ v, 0 ≤ ⟪v, R v⟫)
    (gradient : HasGradientAt H τ (x t))
    (motion : HasDerivAt x (J τ - R τ + G u) t) :
    HasDerivAt (H ∘ x) (⟪G.adjoint τ, u⟫ - ⟪τ, R τ⟫) t ∧ 0 ≤ ⟪τ, R τ⟫ := by
  refine ⟨?_, positive τ⟩
  have d := gradient.hasFDerivAt.comp_hasDerivAt t motion
  simpa [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_sub_right,
    internal_power_zero skew, ContinuousLinearMap.adjoint_inner_left, sub_eq_neg_add] using d

theorem passivity {H P D : ℝ → ℝ} {a b lower : ℝ} (hab : a ≤ b)
    (bound : ∀ t ∈ Icc a b, lower ≤ H t) (positive : ∀ t ∈ Icc a b, 0 ≤ D t)
    (balance : ∀ t ∈ uIcc a b, HasDerivAt H (P t - D t) t)
    (power : IntervalIntegrable P volume a b) (loss : IntervalIntegrable D volume a b) :
    (∀ t ∈ Icc a b, 0 ≤ H t - lower) ∧
    (H b - lower) - (H a - lower) ≤ ∫ t in a..b, P t := by
  refine ⟨fun t ht => sub_nonneg.mpr (bound t ht), ?_⟩
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt balance (power.sub loss)
  have le := intervalIntegral.integral_mono_on hab (power.sub loss) power
    (fun t ht => sub_le_self (P t) (positive t ht))
  linarith

/-- 3.3. Les puissances internes des composants se regroupent dans le port agrégé. -/
theorem conservative_composition {ι : Type*} [Fintype ι] {t : ℝ}
    (H : ι → ℝ → ℝ) (external internal loss : ι → ℝ)
    (M : E →L[ℝ] E) (y : E) (skew : Skew M)
    (wiring : ∑ i, internal i = ⟪y, M y⟫)
    (balance : ∀ i, HasDerivAt (H i) (external i + internal i - loss i) t)
    (positive : ∀ i, 0 ≤ loss i) :
    HasDerivAt (fun s => ∑ i, H i s) ((∑ i, external i) - ∑ i, loss i) t ∧
    0 ≤ ∑ i, loss i := by
  refine ⟨?_, Finset.sum_nonneg fun i _ => positive i⟩
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, wiring, internal_power_zero skew] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => balance i)

theorem parent_passivity {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    (H external internal loss : ι → ℝ → ℝ) (M : ℝ → E →L[ℝ] E) (y : ℝ → E)
    (skew : ∀ t, Skew (M t))
    (wiring : ∀ t, ∑ i, internal i t = ⟪y t, M t (y t)⟫)
    (balance : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (H i) (external i t + internal i t - loss i t) t)
    (storage : ∀ t ∈ Icc a b, ∀ i, 0 ≤ H i t) (positive : ∀ t ∈ Icc a b, ∀ i, 0 ≤ loss i t)
    (power : IntervalIntegrable (fun t => ∑ i, external i t) volume a b)
    (dissipation : IntervalIntegrable (fun t => ∑ i, loss i t) volume a b) :
    (∀ t ∈ Icc a b, 0 ≤ ∑ i, H i t) ∧
    (∑ i, H i b) - (∑ i, H i a) ≤ ∫ t in a..b, ∑ i, external i t := by
  have total t (ht : t ∈ Icc a b) := conservative_composition H
    (external · t) (internal · t) (loss · t) (M t) (y t) (skew t) (wiring t)
    (balance t ht) (positive t ht)
  simpa using passivity (H := fun t => ∑ i, H i t) (lower := 0) hab
    (fun t ht => Finset.sum_nonneg fun i _ => storage t ht i) (fun t ht => (total t ht).2)
    (fun t ht => (total t (uIcc_of_le hab ▸ ht)).1) power dissipation

/-- 3.5. L représente J − R, K la différentielle du gradient et u l'entrée fixée. -/
theorem linearization {L : E → E →L[ℝ] E} {G : E → U →L[ℝ] E} {τ : E → E} {x : E}
    {dL : E →L[ℝ] E →L[ℝ] E} {dG : E →L[ℝ] U →L[ℝ] E} {K : E →L[ℝ] E}
    (hL : HasFDerivAt L dL x) (hG : HasFDerivAt G dG x) (hτ : HasFDerivAt τ K x)
    (u : U) (ξ : E) :
    fderiv ℝ (fun z => L z (τ z) + G z u) x ξ =
      L x (K ξ) + dL ξ (τ x) + dG ξ u := by
  have d := ((hL.clm_apply hτ).add (hG.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x))).fderiv
  simpa [Pi.add_def] using congrArg (fun A : E →L[ℝ] E => A ξ) d

theorem linearization_reduced {L : E → E →L[ℝ] E} {G : E → U →L[ℝ] E} {τ : E → E} {x : E}
    {dL : E →L[ℝ] E →L[ℝ] E} {dG : E →L[ℝ] U →L[ℝ] E} {K : E →L[ℝ] E}
    (hL : HasFDerivAt L dL x) (hG : HasFDerivAt G dG x) (hτ : HasFDerivAt τ K x)
    (u : U) (ξ : E) (vanish : (dL = 0 ∧ dG = 0) ∨ (τ x = 0 ∧ u = 0)) :
    fderiv ℝ (fun z => L z (τ z) + G z u) x ξ = L x (K ξ) := by
  rw [linearization hL hG hτ]
  rcases vanish with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

end TST.PortHamiltonian
