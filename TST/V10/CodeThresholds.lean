module

public import TST.V10.JointSymbols
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.CodeThresholds
open Finset
open scoped Classical

/-! Page 18. Commands are indexed by the situation they exclude.
none is the common command. The specialist excluding x+1 is optimal at x. -/
open DecisionCodes JointSymbols Profiles
abbrev Action := Option Letter

def score (x : Letter) : Action → ℕ
  | none => 2
  | some a => if x = a then 0 else if a = x+1 then 5 else 4

theorem best (x : Letter) : high (score x) = 5 := by
  have good : score x (some (x+1)) = 5 := by revert x; decide
  apply le_antisymm
  · apply high_le
    intro a
    cases a with
    | none => simp [score]
    | some a => simp only [score]; split_ifs <;> decide
  exact good ▸ le_high (score x) (some (x+1))

theorem exact_rule (x : Letter) (a : Action) :
    qualified score 1 0 x a ↔ a = some (x+1) := by
  rw [qualified,best]
  revert x a
  decide

theorem intermediate {k ε : ℕ} (hk : k = 1 ∨ k = 2)
    (lo : 1 ≤ ε) (hi : ε < 3 ∨ k = 2) (x : Letter) (a : Action) :
    qualified score k ε x a ↔ ∃ z, a = some z ∧ x ≠ z := by
  rw [qualified,best]
  cases a with
  | none => simp [score]; omega
  | some a => simp [score]; split_ifs <;> simp_all <;> omega

theorem three : IsLeast {n | Code (qualified score 1 0) n} 3 := by
  refine ⟨⟨id,fun x => some (x+1),fun x => (exact_rule x _).mpr rfl⟩,?_⟩
  rintro n ⟨enc,dec,h⟩
  have inj : Function.Injective enc := by
    intro x y he
    have eq := (exact_rule x _).mp (h x)
    rw [he,(exact_rule y _).mp (h y)] at eq
    have cancel : ∀ i j : Letter, i+1 = j+1 → i = j := by decide
    exact cancel x y (Option.some.inj eq.symm)
  simpa [Letter] using Fintype.card_le_of_injective _ inj

theorem two {k ε : ℕ} (hk : k = 1 ∨ k = 2) (lo : 1 ≤ ε) (hi : ε < 3 ∨ k = 2) :
    IsLeast {n | Code (qualified score k ε) n} 2 := by
  have iff := intermediate hk lo hi
  obtain ⟨enc,dec,h⟩ := one_site.1
  refine ⟨⟨fun x => enc (fun _ => x),fun i => some (dec i 0),fun x =>
    (iff x _).mpr ⟨_,rfl,h (fun _ => x) 0⟩⟩,?_⟩
  rintro n ⟨e,d,ok⟩
  apply one_site.2
  refine ⟨fun x => e (x 0),fun i _ => (d i).getD 0,fun x j => ?_⟩
  obtain ⟨z,hz,ne⟩ := (iff _ _).mp (ok (x 0))
  change x j ≠ (d (e (x 0))).getD 0
  rw [Subsingleton.elim j 0,hz]
  exact ne

theorem one {ε : ℕ} (h : 3 ≤ ε) :
    IsLeast {n | Code (qualified score 1 ε) n} 1 := by
  refine ⟨⟨fun _ => 0,fun _ => none,fun x => ?_⟩,?_⟩
  · rw [qualified,best]
    simp [score]; omega
  rintro n ⟨e,_,_⟩
  exact Nat.zero_lt_of_lt (e 0).isLt

end TST.V10.CodeThresholds
