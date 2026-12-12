module

public import TST.Experiment
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TST.FiniteJKO
open Finset

/-- Probability vectors on the specified support, including its boundary. -/
def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

variable {I : Type*} [Fintype I] {p q r : I → ℝ} {h : ℝ}

theorem compact_simplex (I : Type*) [Fintype I] : IsCompact (simplex I) := by
  have closed : IsClosed (simplex I) :=
    (isClosed_Ici (a := (0 : I → ℝ))).inter
      (isClosed_eq (continuous_finsetSum univ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset closed ?_
  intro q hq
  refine ⟨hq.1, fun i => ?_⟩
  exact (single_le_sum (fun j _ => hq.1 j) (mem_univ i)).trans_eq hq.2

theorem convex_simplex (I : Type*) [Fintype I] : Convex ℝ (simplex I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hx.2, hy.2, mul_one, hab]

abbrev Plan (I : Type*) := I × I → ℝ

def row (γ : Plan I) (i : I) := ∑ j, γ (i,j)
def col (γ : Plan I) (j : I) := ∑ i, γ (i,j)

def plans (r : I → ℝ) := simplex (I × I) ∩ {γ | col γ = r}

def couplings (q r : I → ℝ) := plans r ∩ {γ | row γ = q}

theorem row_mem {γ : Plan I} (hγ : γ ∈ simplex (I × I)) : row γ ∈ simplex I :=
  ⟨fun i => sum_nonneg fun j _ => hγ.1 (i,j), (Fintype.sum_prod_type γ).symm.trans hγ.2⟩

theorem independent (hq : q ∈ simplex I) (hr : r ∈ simplex I) :
    (fun ij : I × I => q ij.1 * r ij.2) ∈ couplings q r := by
  refine ⟨⟨⟨fun ij => mul_nonneg (hq.1 _) (hr.1 _), ?_⟩, ?_⟩, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hr.2, mul_one, hq.2]
  · funext j
    simp only [col, ← sum_mul, hq.2, one_mul]
  · funext i
    simp only [row, ← mul_sum, hr.2, mul_one]

theorem continuous_row : Continuous (row (I := I)) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_apply (i,j)

theorem compact_plans (r : I → ℝ) : IsCompact (plans r) :=
  (compact_simplex _).inter_right (isClosed_eq
    (continuous_pi fun j => continuous_finsetSum _ fun i _ => continuous_apply (i,j))
    continuous_const)

theorem compact_couplings (q r : I → ℝ) : IsCompact (couplings q r) :=
  (compact_plans _).inter_right (isClosed_eq continuous_row continuous_const)

variable (C : Plan I)

/-- C is the pairwise cost, without the time-step factor. -/
def expense (γ : Plan I) := ∑ ij, γ ij * C ij

theorem continuous_expense : Continuous (expense C) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

def transport (r q : I → ℝ) := sInf (expense C '' couplings q r)

theorem optimal_plan (hq : q ∈ simplex I) (hr : r ∈ simplex I) :
    ∃ γ ∈ couplings q r, expense C γ = transport C r q ∧
      ∀ η ∈ couplings q r, transport C r q ≤ expense C η := by
  obtain ⟨γ, hγ, best⟩ := (compact_couplings q r).exists_isMinOn
    ⟨_, independent hq hr⟩ (continuous_expense C).continuousOn
  have least : IsLeast (expense C '' couplings q r) (expense C γ) := by
    refine ⟨Set.mem_image_of_mem _ hγ, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact isMinOn_iff.mp best η hη
  rw [transport, least.csInf_eq]
  exact ⟨γ, hγ, rfl, isMinOn_iff.mp best⟩

theorem convex_transport (hr : r ∈ simplex I) :
    ConvexOn ℝ (simplex I) (transport C r) := by
  refine ⟨convex_simplex I, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨γ, hγ, eqγ, _⟩ := optimal_plan C hx hr
  obtain ⟨η, hη, eqη, _⟩ := optimal_plan C hy hr
  obtain ⟨_, _, _, bound⟩ := optimal_plan C (convex_simplex I hx hy ha hb hab) hr
  have cols : col (a • γ + b • η) = r := by
    have hc : col (a • γ + b • η) = a • col γ + b • col η := by
      funext j
      simp only [col, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [hc, show col γ = r from hγ.1.2, show col η = r from hη.1.2, ← add_smul, hab, one_smul]
  have rows : row (a • γ + b • η) = a • x + b • y := by
    rw [← show row γ = x from hγ.2, ← show row η = y from hη.2]
    funext i
    simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  refine (bound _ ⟨⟨convex_simplex _ hγ.1.1 hη.1.1 ha hb hab, cols⟩, rows⟩).trans_eq ?_
  rw [← eqγ, ← eqη]
  simp only [expense, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum]

private theorem split_log (hp : ∀ i, 0 < p i) (x : I → ℝ) :
    Experiment.klSum x p =
      (∑ i, x i * Real.log (x i)) - ∑ i, x i * Real.log (p i) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : x i = 0
  · simp [hz]
  rw [Real.log_div hz (hp i).ne', mul_sub]

/-- Continuity at the boundary uses the continuous extension of x log x. -/
theorem continuous_kl (hp : ∀ i, 0 < p i) :
    Continuous (fun x => Experiment.klSum x p) := by
  simp_rw [split_log hp]
  exact (continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i)).sub
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)

theorem strict_kl (hp : ∀ i, 0 < p i) :
    StrictConvexOn ℝ (simplex I) (fun x => Experiment.klSum x p) := by
  refine ⟨convex_simplex I, ?_⟩
  intro x hx y hy ne a b ha hb hab
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  have strict :
      (∑ i, (a * x i + b * y i) * Real.log (a * x i + b * y i)) <
      ∑ i, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) := by
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · exact Real.strictConvexOn_mul_log.convexOn.2
        (show x i ∈ Set.Ici 0 from hx.1 _) (show y i ∈ Set.Ici 0 from hy.1 _) ha.le hb.le hab
    · exact Real.strictConvexOn_mul_log.2
        (show x j ∈ Set.Ici 0 from hx.1 _) (show y j ∈ Set.Ici 0 from hy.1 _) hj ha hb hab
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at strict
  simp only [split_log hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have linear :
      (∑ i, (a * x i + b * y i) * Real.log (p i)) =
        a * (∑ i, x i * Real.log (p i)) + b * ∑ i, y i * Real.log (p i) := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [linear]
  linarith

def objective (p r : I → ℝ) (h : ℝ) (q : I → ℝ) :=
  Experiment.klSum q p + transport C r q / (2 * h)

theorem strict_objective (hp : ∀ i, 0 < p i) (hr : r ∈ simplex I) (hh : 0 < h) :
    StrictConvexOn ℝ (simplex I) (objective C p r h) := by
  have cv := (convex_transport C hr).smul (show 0 ≤ (2 * h)⁻¹ by positivity)
  have eq : objective C p r h = (fun x => Experiment.klSum x p) +
      (fun x => (2 * h)⁻¹ • transport C r x) := by
    funext x
    simp only [objective, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [eq]
  exact (strict_kl hp).add_convexOn cv

/-- Minimize first over plans with fixed second marginal. This avoids
assuming continuity of an infimum depending on the first marginal. -/
theorem exists_step (hp : ∀ i, 0 < p i) (hr : r ∈ simplex I) (hh : 0 < h) :
    ∃ q ∈ simplex I, IsMinOn (objective C p r h) (simplex I) q := by
  let score (γ : Plan I) := Experiment.klSum (row γ) p + expense C γ / (2 * h)
  have cont : Continuous score :=
    ((continuous_kl hp).comp continuous_row).add ((continuous_expense C).div_const _)
  obtain ⟨γ, hγ, best⟩ := (compact_plans r).exists_isMinOn
    ⟨_, (independent hr hr).1⟩ cont.continuousOn
  have hq := row_mem hγ.1
  refine ⟨row γ, hq, isMinOn_iff.mpr fun x hx => ?_⟩
  obtain ⟨_, _, _, bound⟩ := optimal_plan C hq hr
  obtain ⟨η, hη, cost, _⟩ := optimal_plan C hx hr
  calc
    objective C p r h (row γ) ≤ score γ := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (bound γ ⟨hγ, rfl⟩) (by positivity))
    _ ≤ score η := isMinOn_iff.mp best η hη.1
    _ = objective C p r h x := by
      unfold score objective
      rw [show row η = x from hη.2, cost]

/-- Theorem 22.4. Uniqueness concerns the probability vector, not
the coupling. The proof works for every finite real cost matrix. -/
theorem unique_step (hp : ∀ i, 0 < p i) (hr : r ∈ simplex I) (hh : 0 < h) :
    ∃! q, q ∈ simplex I ∧ IsMinOn (objective C p r h) (simplex I) q := by
  obtain ⟨q, hq, best⟩ := exists_step C hp hr hh
  exact ⟨q, ⟨hq, best⟩, fun _ hx =>
    (strict_objective C hp hr hh).eq_of_isMinOn hx.2 best hx.1 hq⟩

end TST.FiniteJKO
