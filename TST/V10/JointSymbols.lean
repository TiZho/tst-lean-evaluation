module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TST.V10.DecisionCodes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.JointSymbols
open Finset
open scoped Classical

/-! Page 19. A specialised command is indexed by the one situation it excludes.
All combinations of sites are admitted. -/
open DecisionCodes
abbrev Letter := Fin 3
abbrev Word (n : ℕ) := Fin n → Letter

def suitable {n : ℕ} (x a : Word n) := ∀ j, x j ≠ a j

def enough (n : ℕ) (k : ℕ) :=
  ∀ (M : Type) (S : Finset M) (a : M → Word n),
    (∀ x, ∃ i ∈ S, suitable x (a i)) → k ≤ S.card

theorem base : enough 0 1 := by
  intro M S a h
  obtain ⟨i,hi,_⟩ := h (fun _ => 0)
  exact card_pos.mpr ⟨i,hi⟩

theorem slice {n k r : ℕ} (h : enough n k) (le : 2*r ≤ 3*k+1) : enough (n+1) r := by
  intro M S a cover
  let F (c : Letter) := S.filter fun i => c ≠ a i 0
  have each (c : Letter) : k ≤ (F c).card := by
    refine h M (F c) (fun i j => a i j.succ) (fun x => ?_)
    obtain ⟨i,hi,ok⟩ := cover (Fin.cons c x)
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,fun j => ?_⟩
    · simpa using ok 0
    simpa using ok j.succ
  have two (i : M) : (∑ c : Letter, if c ≠ a i 0 then 1 else 0 : ℕ) = 2 := by
    generalize a i 0 = y
    revert y
    decide
  have count : 3*k ≤ S.card * 2 := by
    calc
      _ = ∑ _c : Letter, k := by simp [Letter]
      _ ≤ ∑ c : Letter, (F c).card := sum_le_sum fun c _ => each c
      _ = ∑ c : Letter, ∑ i ∈ S, if c ≠ a i 0 then 1 else 0 := by
        apply sum_congr rfl
        intro c _
        rw [← sum_filter]
        simp [F]
      _ = _ := by rw [sum_comm]; simp only [two]; simp
  omega

theorem two_sites : IsLeast {m | Code (@suitable 2) m} 3 := by
  have third : ∀ a b : Letter, ∃ i : Letter, a ≠ i ∧ b ≠ i := by decide
  choose pick ok using third
  refine ⟨⟨fun x => pick (x 0) (x 1),fun i _ => i,fun x j => ?_⟩,?_⟩
  · rcases (show j = 0 ∨ j = 1 by revert j; decide) with rfl|rfl
    · exact (ok (x 0) (x 1)).1
    exact (ok (x 0) (x 1)).2
  rintro m ⟨e,d,h⟩
  have lb : enough 2 3 := slice (k := 2) (slice base (by decide)) (by decide)
  simpa using lb (Fin m) univ d (fun x => ⟨e x,mem_univ _,h x⟩)

theorem four_lower : enough 4 8 :=
  slice (k := 5) (slice (k := 3) (slice (k := 2) (slice base (by decide))
    (by decide)) (by decide)) (by decide)

def words : Fin 8 → Word 4 :=
  ![![0,0,0,0], ![1,1,1,1], ![1,2,2,0], ![2,1,0,2],
    ![2,0,1,2], ![1,0,0,1], ![0,2,2,1], ![0,1,1,0]]

set_option maxHeartbeats 800000 in
theorem covers : ∀ a b c d : Letter, ∃ i : Fin 8,
    a ≠ words i 0 ∧ b ≠ words i 1 ∧ c ≠ words i 2 ∧ d ≠ words i 3 := by
  decide +kernel

theorem four_sites : IsLeast {m | Code (@suitable 4) m} 8 := by
  have witness (x : Word 4) : ∃ i, suitable x (words i) := by
    obtain ⟨i,h0,h1,h2,h3⟩ := covers (x 0) (x 1) (x 2) (x 3)
    refine ⟨i,fun j => ?_⟩
    have split : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases split with rfl|rfl|rfl|rfl <;> assumption
  choose enc ok using witness
  refine ⟨⟨enc,words,ok⟩,?_⟩
  rintro m ⟨e,d,h⟩
  simpa using four_lower (Fin m) univ d (fun x => ⟨e x,mem_univ _,h x⟩)

theorem one_site : IsLeast {m | Code (@suitable 1) m} 2 := by
  have witness (x : Word 1) : ∃ i : Fin 2, x 0 ≠ (i.castSucc : Letter) := by
    generalize x 0 = y
    revert y
    decide
  choose enc ok using witness
  refine ⟨⟨enc,fun i _ => i.castSucc,fun x j => ?_⟩,?_⟩
  · rw [Subsingleton.elim j 0]
    exact ok x
  rintro m ⟨e,d,h⟩
  have lb : enough 1 2 := slice base (by decide)
  simpa using lb (Fin m) univ d (fun x => ⟨e x,mem_univ _,h x⟩)

end TST.V10.JointSymbols
