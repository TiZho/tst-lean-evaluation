module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TST.IdentificationEnvelope

open Finset

/-- Rayon d'erreur pour des gains et des erreurs de modèle variables. -/
noncomputable def radius (L ε : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | k + 1 => L k * radius L ε initial k + ε k

/-- Chaque erreur locale subit les gains des pas suivants. -/
theorem radius_formula (L ε : ℕ → ℝ) (initial : ℝ) (n : ℕ) :
    radius L ε initial n = (∏ j ∈ range n, L j) * initial +
      ∑ i ∈ range n, ε i * ∏ j ∈ Ico (i + 1) n, L j := by
  induction n with
  | zero => simp [radius]
  | succ k ih =>
    rw [radius, ih, prod_range_succ, sum_range_succ, Ico_self, prod_empty, mul_one,
      mul_add, mul_sum]
    have terms : ∀ i ∈ range k,
        L k * (ε i * ∏ j ∈ Ico (i + 1) k, L j) =
        ε i * ∏ j ∈ Ico (i + 1) (k + 1), L j := by
      intro i hi
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hi))]
      ring
    rw [sum_congr rfl terms]
    ring

variable {X U W : Type*} [PseudoMetricSpace X]

/-- 13.10. Les deux trajectoires reçoivent la même commande. Les hypothèses
sur le domaine et les perturbations sont locales à l'horizon considéré. -/
theorem trajectory_bound (F : ℕ → X → U → W → X) (predict : ℕ → X → U → X)
    (domain : ℕ → Set X) (allowed : ℕ → X → U → Set W)
    (u : ℕ → U) (w : ℕ → W) (x predicted : ℕ → X)
    (L : ℕ → NNReal) (ε : ℕ → ℝ) (initial : ℝ) (n : ℕ)
    (start : dist (x 0) (predicted 0) ≤ initial)
    (inside : ∀ k < n, x k ∈ domain k ∧ predicted k ∈ domain k)
    (admissible : ∀ k < n, w k ∈ allowed k (x k) (u k))
    (motion : ∀ k < n, x (k+1) = F k (x k) (u k) (w k))
    (forecast : ∀ k < n, predicted (k+1) = predict k (predicted k) (u k))
    (error : ∀ k < n, ∀ y ∈ domain k, ∀ v ∈ allowed k y (u k),
      dist (F k y (u k) v) (predict k y (u k)) ≤ ε k)
    (lip : ∀ k < n, LipschitzOnWith (L k) (fun y => predict k y (u k)) (domain k)) :
    dist (x n) (predicted n) ≤ radius (fun k => L k) ε initial n := by
  suffices bound : ∀ m ≤ n, dist (x m) (predicted m) ≤ radius (fun k => L k) ε initial m by
    exact bound n le_rfl
  intro m
  induction m with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk
    have hk' : k < n := hk
    obtain ⟨hx, hp⟩ := inside k hk'
    rw [motion k hk', forecast k hk', radius]
    have modelError := error k hk' (x k) hx (w k) (admissible k hk')
    have propagated := (lip k hk').dist_le_mul _ hx _ hp
    calc
      _ ≤ _ := dist_triangle _ (predict k (x k) (u k)) _
      _ ≤ ε k + (L k : ℝ) * dist (x k) (predicted k) := add_le_add modelError propagated
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih hk'.le) (L k).coe_nonneg) le_rfl

/-- À un instant fixé, la garde prédite corrigée des deux erreurs certifie la garde réelle. -/
theorem guard_transfer {D : Set X} {g predictedGuard : X → ℝ} {x predicted : X}
    {L : NNReal} {e δ : ℝ} (hx : x ∈ D) (hp : predicted ∈ D)
    (error : ∀ y ∈ D, |g y - predictedGuard y| ≤ δ)
    (lip : LipschitzOnWith L predictedGuard D) (stateError : dist x predicted ≤ e)
    (margin : predictedGuard predicted + L * e + δ ≤ 0) : g x ≤ 0 := by
  have variation := (lip.dist_le_mul x hx predicted hp).trans
    (mul_le_mul_of_nonneg_left stateError L.coe_nonneg)
  rw [Real.dist_eq] at variation
  linarith [(abs_le.mp variation).2, (abs_le.mp (error x hx)).2]

end TST.IdentificationEnvelope
