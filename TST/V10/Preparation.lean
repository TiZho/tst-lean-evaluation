module

public import TST.V10.Diagnostic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace TST.V10.Preparation
open Finset Capacity Diagnostic

variable {J X U K C : Type*} [Fintype J] [DecidableEq X]

/-- J indexes dedicated tasks (scenario, site). L records the final cell.
The stock already includes the common load multiplier. -/
def work (L : J → X) (stock : J → ℝ) (service : J → U → ℝ) (x : X) (u : U) :=
  ∑ j with L j = x, max (stock j - service j u) 0

def need (L : J → X) (stock : J → ℝ) (service : J → U → ℝ) (x : X) :=
  sInf (Set.range (work L stock service x))

variable {L : J → X} {stock : J → ℝ} {service : J → U → ℝ}

/-- Equation (1), with the compact nonempty announcement domain represented
by U itself (for a constrained network use the subtype of admissible times). -/
theorem need_attained [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    (cont : ∀ j, Continuous (service j)) (L : J → X) (stock : J → ℝ) (x : X) :
    IsLeast (Set.range (work L stock service x)) (need L stock service x) := by
  have hc : Continuous (work L stock service x) :=
    continuous_finsetSum _ fun j _ => (continuous_const.sub (cont j)).max continuous_const
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have least : IsLeast (Set.range (work L stock service x)) (work L stock service x u) := by
    refine ⟨⟨u, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hu (Set.mem_univ v)
  unfold need
  rw [least.csInf_eq]
  exact least

/-- A cut of leaves charges each task of these leaves exactly once. -/
theorem demand_work (L : J → X) (stock : J → ℝ) (service : J → U → ℝ)
    (u : X → U) (A : Finset X) :
    demand (fun x => work L stock service x (u x)) A =
      ∑ j with L j ∈ A, max (stock j - service j (u (L j))) 0 := by
  unfold demand work
  rw [← sum_fiberwise_of_maps_to (t := A) (g := L) (fun j hj => (mem_filter.mp hj).2)]
  apply sum_congr rfl
  intro x hx
  have eq : ({j | L j ∈ A} : Finset J).filter (fun j => L j = x) =
      univ.filter (fun j => L j = x) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩
  rw [eq]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

variable [Fintype K] [Fintype C] [DecidableEq C]

/-- The preparatory table is shared at each dated history. Only the final
announcement depends on the final cell; it is common to all its tasks. -/
def Resolves (L : J → X) (P : K → X → C) (h : K → ℝ)
    (stock : J → ℝ) (service : J → U → ℝ) (R : ℝ) : Prop :=
  ∃ (u : X → U) (f : J → K × C → ℝ), (∀ j a, 0 ≤ f j a) ∧
    (∀ j a, P a.1 (L j) ≠ a.2 → f j a = 0) ∧
    (∀ a, ∑ j, f j a ≤ R * h a.1) ∧
    (∀ j, stock j ≤ (∑ a, f j a) + service j (u (L j)))

variable {P : K → X → C} {h : K → ℝ} {R : ℝ}
  [TopologicalSpace U] [CompactSpace U] [Nonempty U]

theorem need_nonneg (cont : ∀ j, Continuous (service j)) (L : J → X) (stock : J → ℝ) :
    0 ≤ need L stock service := by
  intro x
  obtain ⟨u, eq⟩ := (need_attained cont L stock x).1
  rw [← eq]
  exact sum_nonneg fun _ _ => le_max_right _ _

variable [Fintype X]

omit [DecidableEq C] in
/-- Necessity, by collecting the actual preparatory volumes per leaf. -/
theorem collect_policy (cont : ∀ j, Continuous (service j))
    (ok : Resolves L P h stock service R) : Policy P h (need L stock service) R := by
  obtain ⟨u, f, nn, supp, budget, deliver⟩ := ok
  refine ⟨fun x a => ∑ j with L j = x, f j a, fun x a => sum_nonneg fun j _ => nn j a,
    ?_, ?_, ?_⟩
  · intro x a out
    apply sum_eq_zero
    intro j hj
    exact supp j a (by rw [(mem_filter.mp hj).2]; exact out)
  · intro a
    rw [sum_fiberwise]
    exact budget a
  · intro x
    apply ((need_attained cont L stock x).2 ⟨u x, rfl⟩).trans
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    have le := deliver j
    rw [(mem_filter.mp hj).2] at le
    exact max_le (sub_le_iff_le_add.mpr le) (sum_nonneg fun a _ => nn j a)

variable [Nonempty K]

/-- Note 03, theorem 1. Sufficiency follows by projecting an arbitrary
task cut to its final leaves, then routing the individual deficits. -/
theorem resolves_iff_rate (cont : ∀ j, Continuous (service j))
    (hh : ∀ k, 0 < h k) (hr : 0 ≤ R) :
    Resolves L P h stock service R ↔ rate P h (need L stock service) ≤ R := by
  refine ⟨fun ok => (policy_iff_rate hh (need_nonneg cont L stock) hr).mp
    (collect_policy cont ok), ?_⟩
  intro bound
  classical
  choose u hu using fun x => (need_attained cont L stock x).1
  let d (j : J) := max (stock j - service j (u (L j))) 0
  have nn : 0 ≤ d := fun _ => le_max_right _ _
  have ok : Policy (fun k => P k ∘ L) h d R := by
    apply (policy_iff_cuts hh nn hr).mpr
    intro A
    have cut := (rate_le hh hr).mp bound (A.image L)
    rw [← show (fun x => work L stock service x (u x)) = need L stock service
      from funext hu, demand_work] at cut
    have eq : duration (fun k => P k ∘ L) h A = duration P h (A.image L) := by
      simp only [duration, image_image]
    rw [eq]
    exact (sum_le_sum_of_subset_of_nonneg
      (show A ⊆ univ.filter (fun j => L j ∈ A.image L) from
        fun j hj => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem L hj⟩)
      (fun j _ _ => nn j)).trans cut
  obtain ⟨f, pos, supp, budget, deliver⟩ := ok
  exact ⟨u, f, pos, supp, budget, fun j =>
    sub_le_iff_le_add.mp ((le_max_left _ _).trans (deliver j))⟩

omit [DecidableEq X] [Fintype C] [Nonempty K] in
theorem rate_nonneg (P : K → X → C) (h : K → ℝ) (g : X → ℝ) :
    0 ≤ rate P h g := by
  simpa [demand] using ratio_le_rate P h g ∅

theorem least_rate (cont : ∀ j, Continuous (service j))
    (hh : ∀ k, 0 < h k) :
    IsLeast {r | 0 ≤ r ∧ Resolves L P h stock service r}
      (rate P h (need L stock service)) := by
  have pos := rate_nonneg P h (need L stock service)
  exact ⟨⟨pos, (resolves_iff_rate cont hh pos).mpr le_rfl⟩,
    fun _ ok => (resolves_iff_rate cont hh ok.1).mp ok.2⟩

/-- Least additional uniform preparation rate. A cut with no shortfall
requires no increase, including when all terminal tasks are already covered. -/
theorem least_extra (cont : ∀ j, Continuous (service j))
    (hh : ∀ k, 0 < h k) (hr : 0 ≤ R) :
    IsLeast {δ | 0 ≤ δ ∧ Resolves L P h stock service (R + δ)}
      (max (rate P h (need L stock service) - R) 0) := by
  let δ := max (rate P h (need L stock service) - R) 0
  have nn : 0 ≤ δ := le_max_right _ _
  refine ⟨⟨nn, (resolves_iff_rate cont hh (add_nonneg hr nn)).mpr ?_⟩, ?_⟩
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  · rintro e ⟨he, ok⟩
    have le := (resolves_iff_rate cont hh (add_nonneg hr he)).mp ok
    rw [add_comm] at le
    exact max_le (sub_le_iff_le_add.mpr le) he

end TST.V10.Preparation
