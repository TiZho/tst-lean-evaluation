module

public import TST.V10.BankDeadlines
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Route Trust

/-- True denotes a missing reply. The scenario includes the loss of the
observation itself, not just the set of unusable procedures. -/
abbrev Situation := World × Bool
def message (z : Situation) : Option World := if z.2 then none else some (bit z.1)
def hidden (y : Option World) := univ.filter (fun z => message z = y)
def severity (w : ℝ) (z : Situation) := weight z.1 + if z.2 then w else 0
def usable (z : Situation) (p : Route) := p ∉ z.1 ∧ ready 4 4 50 0 p
def fallback : Option World → Route
  | none => A
  | some y => if A ∈ y then B else A

theorem silence_iff (w k : ℝ) :
    Wins (restrict hidden (severity w) k) usable ↔ k < min 2 (1+w) := by
  constructor
  · rintro ⟨π,h⟩
    have result (z : Situation) (hz : severity w z ≤ k) :
        usable z (π (message z)) :=
      h _ z (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hz⟩)
    apply lt_min
    · by_contra! h2
      have fail := result ({A,B},false) (by norm_num [severity,weight]; exact h2)
      simp [usable,message,bit] at fail
      cases e : π (some {A}) <;> rw [e] at fail <;> norm_num [ready] at fail
    · by_contra! h1
      have fail := result ({π none},true) (by simpa [severity,weight] using h1)
      simp [usable,message] at fail
  · intro h
    obtain ⟨h2,h1⟩ := lt_min_iff.mp h
    refine ⟨fallback,?_⟩
    rintro y ⟨F,s⟩ a
    obtain ⟨m,le⟩ := mem_filter.mp a
    rw [← (mem_filter.mp m).2]
    cases s
    · have small : F.card < 2 := by
        have le' : (F.card : ℝ) ≤ k := by simpa [severity,weight] using le
        exact_mod_cast le'.trans_lt h2
      by_cases ha : A ∈ F
      · have hb : B ∉ F := fun hb => (by decide : B ≠ A)
          (card_le_one.mp (by omega : F.card ≤ 1) _ hb _ ha)
        norm_num [fallback,usable,message,bit,ha,hb,ready]
      · norm_num [fallback,usable,message,bit,ha,ready]
    · have lt : (F.card : ℝ) < 1 := by
        simp [severity,weight] at le
        linarith
      have empty : F = ∅ := card_eq_zero.mp (by
        have : F.card < 1 := by exact_mod_cast lt
        omega)
      norm_num [fallback,usable,message,empty,ready]

theorem silent_margin (w : ℝ) :
    margin hidden (severity w) usable = ↑(min 2 (1+w)) := by
  apply Frontier.ext_budget
  intro k
  rw [← not_lt,margin_iff,silence_iff,not_lt,WithTop.coe_le_coe]

theorem shared_loss {d : Situation → ℝ} (a : d ({A},true) ≤ 1) (b : d ({B},true) ≤ 1) :
    margin hidden d usable ≤ ↑(1:ℝ) := by
  rw [← not_lt,margin_iff]
  rintro ⟨π,h⟩
  have ha := h none ({A},true) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,a⟩)
  have hb := h none ({B},true) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,b⟩)
  cases e : π none
  · rw [e] at ha
    exact ha.1 (mem_singleton_self _)
  · rw [e] at hb
    exact hb.1 (mem_singleton_self _)
  · rw [e] at ha
    norm_num [usable,ready] at ha

end TST.V10.Bank
