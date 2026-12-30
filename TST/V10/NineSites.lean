module

public import TST.V10.ReportTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Urgency.Nine
open Finset
open scoped Classical

/-! Nine sites, three silent ones. The relay's default response is numbered
zero without loss of generality. For each pair, the two non-neutral inputs
are the two possible local urgencies. -/

variable {n : ℕ}

def hits (y a b : Fin (n+1)) : ℕ :=
  (if a = y then 1 else 0) + (if b = y then 1 else 0)

def loadAt (y a b c d e f : Fin (n+1)) : ℕ :=
  (if y = 0 then 3 else 0) + hits y a b + hits y c d + hits y e f

/-- On a binary incoming link an urgency can be hidden in the default.
If both urgencies are visible they must use the same second symbol. -/
def binary (a b : Fin (n+1)) : Prop := a = 0 ∨ b = 0 ∨ a = b

theorem encoded (a b : Fin (n+1)) :
    binary a b ↔ ∃ z, (a = 0 ∨ a = z) ∧ (b = 0 ∨ b = z) := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨b,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨a,Or.inr rfl,Or.inl rfl⟩
    exact ⟨a,Or.inr rfl,Or.inr rfl⟩
  rintro ⟨z,ha,hb⟩
  unfold binary
  grind

theorem overload (a b c d e f : Fin 3)
    (ab : binary a b) (cd : binary c d) (ef : binary e f) :
    ∃ y, 4 ≤ loadAt y a b c d e f := by
  by_cases h : 4 ≤ loadAt 0 a b c d e f
  · exact ⟨0,h⟩
  have nonzero : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ f ≠ 0 := by
    simp only [loadAt,hits,↓reduceIte] at h
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals intro eq; rw [eq] at h; simp only [↓reduceIte] at h; omega
  have aa : a = b := (ab.resolve_left nonzero.1).resolve_left nonzero.2.1
  have cc : c = d := (cd.resolve_left nonzero.2.2.1).resolve_left nonzero.2.2.2.1
  have ee : e = f := (ef.resolve_left nonzero.2.2.2.2.1).resolve_left nonzero.2.2.2.2.2
  subst b d f
  have dup : a = c ∨ a = e ∨ c = e := by omega
  rcases dup with rfl|rfl|rfl
  · exact ⟨a,by simp [loadAt,hits]; omega⟩
  · exact ⟨a,by simp [loadAt,hits]; omega⟩
  exact ⟨c,by simp [loadAt,hits]⟩

theorem sharp : ∀ y : Fin 3, loadAt y 1 1 2 2 2 2 ≤ 4 := by decide

theorem relay_repair : ∀ y : Fin 4, loadAt y 1 1 2 2 3 3 ≤ 3 := by decide

theorem pair_repair : ∀ y : Fin 3, loadAt y 1 2 1 1 2 2 ≤ 3 := by decide

end TST.V10.Urgency.Nine
