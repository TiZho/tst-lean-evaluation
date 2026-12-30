module

public import TST.V10.ClosedTests
public import TST.V10.Reinforcement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

open SafetyGame Trust

structure System (X I : Type*) where
  rows : X → I → Option X → ℕ
  live : ∀ x i, ∃ z, rows x i z = 0

variable {X I J : Type*} (A : System X I) (B : System X J)

def game (k : ℕ) : Game X I (Option X) where
  allowed := Set.univ
  legal := fun _ _ => True
  possible := fun x i z => A.rows x i z ≤ k
  nonempty := fun x i _ => (A.live x i).imp fun _ h => h.le.trans (Nat.zero_le _)
  safe := fun _ _ z => z ≠ none
  next := fun x _ z => z.getD x

variable [Fintype X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {L e i j : ℕ}

theorem predecessor (Y : Set X) (x : X) (h : i < L) :
    x ∈ (game A i).step Y ↔ i < value L (A.rows x) (test L Y) := by
  constructor
  · rintro ⟨_,a,_,ok⟩
    apply lt_of_lt_of_le _ (le_high (fun b => score L (A.rows x b) (test L Y)) a)
    apply (passes L _ _ h).mpr
    exact ⟨Nat.lt_of_not_ge (fun bad => (ok none bad).1 rfl),
      fun y hy => (ok (some y) (Nat.le_of_lt_succ hy)).2⟩
  · intro hx
    obtain ⟨a,ha⟩ := high_at fun b => score L (A.rows x b) (test L Y)
    rw [value,ha] at hx
    obtain ⟨safe,sub⟩ := (passes L _ _ h).mp hx
    refine ⟨Set.mem_univ _,a,trivial,?_⟩
    rintro (_|y) hy
    · exact (Nat.not_lt_of_ge hy safe).elim
    exact ⟨Option.some_ne_none _,sub (show y ∈ target (A.rows x a) (i+1) from Nat.lt_succ_of_le hy)⟩

variable (bound : ∀ x, closedBound L (A.rows x) (B.rows x) e)
include bound

theorem step_transfer (Y : Set X) (h : i+e < L) :
    (game A (i+e)).step Y ⊆ (game B i).step Y := by
  intro x hx
  have t := (predecessor A Y x h).mp hx
  have := bound x Y
  exact (predecessor B Y x (show i < L by omega)).mpr (by omega)

theorem kernel_transfer (h : j+e < L) :
    (game A (j+e)).kernel ⊆ (game B j).kernel := by
  apply (game B j).greatest
  exact (game A (j+e)).fixed.subset.trans (step_transfer A B bound _ h)

theorem basin_transfer (ij : i < j) (h : j+e < L) (n : ℕ) :
    basin (game A (i+e)) (game A (j+e)) n ⊆ basin (game B i) (game B j) n := by
  induction n with
  | zero => exact kernel_transfer A B bound h
  | succ n ih =>
    rw [basin,basin]
    exact Set.union_subset_union ih ((step_transfer A B bound _ (by omega)).trans
      ((game B i).step_mono ih))

/-- Theorem 7.7 at the level of causal policies, even with different action types. -/
theorem policy_transfer (ij : i < j) (h : j+e < L) (n : ℕ) (x : X)
    (win : ∃ π, reaches (game A (i+e)) (game A (j+e)) n π [] x) :
    ∃ π, reaches (game B i) (game B j) n π [] x :=
  (reinforce_iff _ _ _ _).mp (basin_transfer A B bound ij h n
    ((reinforce_iff _ _ _ _).mpr win))

end TST.V10.Profiles
