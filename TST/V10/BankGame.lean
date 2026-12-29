module

public import TST.V10.Reinforcement
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open SafetyGame Trust

inductive State | S | P | R | G | E | Z deriving DecidableEq
open State
instance : Fintype State := ⟨{S,P,R,G,E,Z},by intro x; cases x <;> simp⟩

/-- Each action covers the current batch before the state transition.
At S the two command bits select stay, prepare or borrow. Elsewhere only
the environment bit can change the outcome. -/
def nextState (loop expire : Bool) (x : State) (a : Bool × Bool) (o : Bool) :=
  match x with
  | S => if a.1 then P else if a.2 then E else S
  | P => if o then R else G
  | R => if loop && o then R else G
  | G => if expire && o then S else G
  | E => Z
  | Z => Z

def level : State → ℕ
  | S | P | R => 1
  | G | E => 2
  | Z => 0

def bank (loop expire : Bool) (k : ℕ) : Game State (Bool × Bool) Bool where
  allowed := Set.univ
  legal _ _ := True
  possible _ _ _ := True
  nonempty _ _ _ := ⟨false,trivial⟩
  safe x _ _ := k ≤ level x
  next := nextState loop expire

def baseSet : Set State := {S,P,R,G}
def goal (expire : Bool) : Set State := if expire then ∅ else {G}

theorem step_test (l e : Bool) (k : ℕ) (U : Set State) (x : State) :
    x ∈ (bank l e k).step U ↔ k ≤ level x ∧
      (match x with
      | S => S ∈ U ∨ P ∈ U ∨ E ∈ U
      | P => G ∈ U ∧ R ∈ U
      | R => G ∈ U ∧ (l = true → R ∈ U)
      | G => G ∈ U ∧ (e = true → S ∈ U)
      | E => Z ∈ U
      | Z => Z ∈ U) := by
  cases x <;> simp [Game.step,bank,Prod.exists,Bool.exists_bool,Bool.forall_bool,nextState]
    <;> (try split_ifs) <;> grind

private theorem fixed_in_two (g : Game State (Bool × Bool) Bool) (U : Set State)
    (inv : U ⊆ g.step U) (out : g.step (g.step Set.univ) ⊆ U) : g.kernel = U := by
  refine Set.Subset.antisymm ?_ (g.greatest inv)
  intro x hx
  exact out (g.step_mono (g.step_mono (Set.subset_univ _)) (hx 2))

theorem kernels (loop expire : Bool) :
    (bank loop expire 1).kernel = baseSet ∧ (bank loop expire 2).kernel = goal expire := by
  constructor
  · apply fixed_in_two <;> intro x <;> cases x <;>
      simp [baseSet,step_test,level]
  · apply fixed_in_two <;> intro x <;> cases expire <;> cases x <;>
      simp [goal,step_test,level]

abbrev stages (l e : Bool) := basin (bank l e 1) (bank l e 2)

theorem layers :
    stages false false 0 = {G} ∧ stages false false 1 = {G,R} ∧
    stages false false 2 = {G,R,P} ∧ stages false false 3 = baseSet := by
  have zero : stages false false 0 = {G} := (kernels false false).2
  have one : stages false false 1 = {G,R} := by
    change stages false false 0 ∪ (bank false false 1).step (stages false false 0) = _
    rw [zero]
    ext x
    cases x <;> simp [step_test,level]
  have two : stages false false 2 = {G,R,P} := by
    change stages false false 1 ∪ (bank false false 1).step (stages false false 1) = _
    rw [one]
    ext x
    cases x <;> simp [step_test,level]
  refine ⟨zero,one,two,?_⟩
  change stages false false 2 ∪ (bank false false 1).step (stages false false 2) = _
  rw [two]
  ext x
  cases x <;> simp [baseSet,step_test,level]

theorem three_windows :
    IsLeast {i | ∃ π, reaches (bank false false 1) (bank false false 2) i π [] S} 3 := by
  rw [rank_iff]
  obtain ⟨a,b,c,d⟩ := layers
  change S ∈ stages false false 3 ∧ ∀ i < 3, S ∉ stages false false i
  constructor
  · simp [d,baseSet]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [a,b,c]

theorem blocked_upgrade (l e : Bool) (bad : l = true ∨ e = true) (n : ℕ) :
    stages l e n = goal e := by
  induction n with
  | zero => exact (kernels l e).2
  | succ n ih =>
    change stages l e n ∪ (bank l e 1).step (stages l e n) = _
    rw [ih]
    ext x
    cases l <;> cases e <;> cases x <;>
      simp [goal,step_test,level] at *

end TST.V10.Bank
