module

public import TST.Recovery
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace TST.Viability.ReserveExample

abbrev State := Fin 3 × Fin 3

/-- false attend, true réduit la charge et dépense une unité de réserve. -/
def moves (x : State) : Finset Bool :=
  if x.1 > 0 ∧ x.2 > 0 then {false, true} else {false}

def dec (k : Fin 3) : Fin 3 := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) k.isLt⟩

def game : Game State Bool where
  moves := moves
  outcomes x reduce := {if reduce then (dec x.1, dec x.2) else x}
  moves_nonempty x := ⟨false, by unfold moves; split <;> simp⟩
  outcomes_nonempty _ _ _ := Finset.singleton_nonempty _

def safe : Finset State := Finset.univ
def target : Finset State := safe.filter fun x => x.1 = 0

def potential (x : State) : Rat := (x.1.val : Rat) ^ 2 / 2

private theorem wait_invariant : safe ⊆ pre game safe safe := by
  intro x hx
  refine (mem_pre game safe).mpr ⟨hx, false, ?_, fun y _ => Finset.mem_univ y⟩
  change false ∈ moves x
  unfold moves
  split <;> simp

private theorem empty_reserve (n : Nat) : (2, 0) ∉ layer game safe target n := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro h
    obtain ⟨_, u, hu, next⟩ := (mem_pre game safe).mp h
    have wait : u = false := by simpa [game, moves] using hu
    subst u
    exact ih (next (2, 0) (Finset.mem_singleton_self _))

/-- Exemple 20.4, sur les neuf états du manuscrit. Les deux états sont viables
et de même potentiel, mais leurs horizons minimaux valent deux et +∞. -/
theorem equal_potential_different_ranks :
    potential (2, 2) = potential (2, 0) ∧
    (2, 2) ∈ kernel game safe ∧ (2, 0) ∈ kernel game safe ∧
    recoveryRank game safe target (2, 2) = some 2 ∧
    recoveryRank game safe target (2, 0) = none := by
  have viable := kernel_greatest game safe safe wait_invariant
  refine ⟨rfl, viable (Finset.mem_univ _), viable (Finset.mem_univ _),
    (rank_eq_some_iff game safe target _ _).mpr ⟨by decide, ?_⟩,
    (rank_eq_none_iff game safe target _).mpr empty_reserve⟩
  intro m hm
  have cases_m : m = 0 ∨ m = 1 := by omega
  rcases cases_m with rfl | rfl <;> decide

end TST.Viability.ReserveExample
