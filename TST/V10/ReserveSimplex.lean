module

public import Mathlib.Topology.Sion
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Anticipation
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Row budgets for both window decisions and dual multipliers. -/
def rows (c : I → ℝ) : Set (I → J → ℝ) :=
  {x | ∀ i, (∀ j, 0 ≤ x i j) ∧ ∑ j, x i j ≤ c i}

omit [Fintype I] in
theorem rows_zero {c : I → ℝ} (hc : 0 ≤ c) : (0 : I → J → ℝ) ∈ rows c :=
  fun i => ⟨fun _ => le_rfl,by simpa using hc i⟩

omit [Fintype I] in
theorem rows_convex (c : I → ℝ) : Convex ℝ (rows c : Set (I → J → ℝ)) := by
  intro x hx y hy a b ha hb eq i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  refine ⟨fun j => add_nonneg (mul_nonneg ha ((hx i).1 j)) (mul_nonneg hb ((hy i).1 j)),?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
    (mul_le_mul_of_nonneg_left (hy i).2 hb)).trans_eq (by rw [← add_mul,eq,one_mul])

omit [Fintype I] in
theorem rows_compact (c : I → ℝ) : IsCompact (rows c : Set (I → J → ℝ)) := by
  have closed : IsClosed (rows c : Set (I → J → ℝ)) := by
    unfold rows
    simp only [Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iInter fun i => (isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : I → J → ℝ)) (b := fun i _ => c i)).of_isClosed_subset closed
  intro x hx
  exact ⟨fun i j => (hx i).1 j,fun i j =>
    (single_le_sum (f := x i) (fun k _ => (hx i).1 k) (mem_univ j)).trans (hx i).2⟩

variable [Nonempty J]
def peak (f : J → ℝ) := max 0 (univ.sup' univ_nonempty f)

def pairing (x f : I → J → ℝ) := ∑ i, ∑ j, x i j * f i j
def charge (c : I → ℝ) (f : I → J → ℝ) := ∑ i, c i * peak (f i)

theorem support {c : I → ℝ} (hc : 0 ≤ c) (f : I → J → ℝ) :
    IsGreatest {r | ∃ x ∈ rows c, pairing x f = r} (charge c f) := by
  constructor
  · have one (i : I) : ∃ a : J → ℝ, ((∀ j, 0 ≤ a j) ∧ ∑ j, a j ≤ c i) ∧
        ∑ j, a j * f i j = c i * peak (f i) := by
      obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (f i)
      unfold peak
      rw [hj]
      rcases le_total 0 (f i j) with pos|neg
      · refine ⟨fun k => if k = j then c i else 0,⟨fun k => ?_,by simp⟩,?_⟩
        · dsimp only; split; exacts [hc i, le_rfl]
        simp [ite_mul,max_eq_right pos]
      exact ⟨0,⟨fun _ => le_rfl,by simpa using hc i⟩,by simp [max_eq_left neg]⟩
    choose x hx using one
    exact ⟨x,fun i => (hx i).1,sum_congr rfl fun i _ => (hx i).2⟩
  rintro r ⟨x,hx,rfl⟩
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hx i).2 (le_max_left 0 _))
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((le_sup' (f i) (mem_univ j)).trans (le_max_right _ _)) ((hx i).1 j)

end TST.V10.Anticipation
