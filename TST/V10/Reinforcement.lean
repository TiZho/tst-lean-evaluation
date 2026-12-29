module

public import TST.V10.SafetyGame
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

open SafetyGame
variable {X A O : Type*} (lo hi : Game X A O)

/-- One lower-level transition at most per window, with immediate stopping
on entry to the upper-level invariant. -/
def basin : ℕ → Set X
  | 0 => hi.kernel
  | n+1 => basin n ∪ lo.step (basin n)

theorem progress (n : ℕ) :
    basin lo hi (n+1) = hi.kernel ∪ lo.step (basin lo hi n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [basin]
    apply Set.Subset.antisymm
    · rintro x (h | h)
      · rw [ih] at h
        exact h.imp_right (fun hx => lo.step_mono (Set.subset_union_left) hx)
      · exact Or.inr h
    · rintro x (h | h)
      · exact Or.inl (ih.symm ▸ (show x ∈ hi.kernel ∪ lo.step (basin lo hi n) from Or.inl h))
      · exact Or.inr h

/-- An observation-based strategy may depend on the clock and the complete
past sequence of information states, but not on the hidden outcome. -/
abbrev Plan (X A : Type*) := ℕ → List X → X → A

def reaches : ℕ → Plan X A → List X → X → Prop
  | 0, _, _, x => x ∈ hi.kernel
  | n+1, π, past, x => x ∈ hi.kernel ∨
    (x ∈ lo.allowed ∧ lo.legal x (π 0 past x) ∧ ∀ o, lo.possible x (π 0 past x) o →
      lo.safe x (π 0 past x) o ∧
        reaches n (fun i => π (i+1)) (x::past) (lo.next x (π 0 past x) o))

theorem necessary (n : ℕ) (π : Plan X A) (past : List X) (x : X)
    (h : reaches lo hi n π past x) : x ∈ basin lo hi n := by
  induction n generalizing π past x with
  | zero => exact h
  | succ n ih =>
    rw [progress]
    rw [reaches] at h
    rcases h with h | ⟨ok,legal,all⟩
    · exact Or.inl h
    · exact Or.inr ⟨ok,π 0 past x,legal,fun o ho =>
        ⟨(all o ho).1,ih _ _ _ (all o ho).2⟩⟩

theorem sufficient [Nonempty A] (n : ℕ) :
    ∃ π : Plan X A, ∀ x ∈ basin lo hi n, ∀ past, reaches lo hi n π past x := by
  induction n with
  | zero => exact ⟨fun _ _ _ => Classical.arbitrary A,fun _ h _ => h⟩
  | succ n ih =>
    obtain ⟨π,good⟩ := ih
    have select (x : X) : ∃ a, x ∈ lo.step (basin lo hi n) →
        lo.legal x a ∧ ∀ o, lo.possible x a o →
          lo.safe x a o ∧ lo.next x a o ∈ basin lo hi n := by
      by_cases h : x ∈ lo.step (basin lo hi n)
      · obtain ⟨a,ok⟩ := h.2
        exact ⟨a,fun _ => ok⟩
      exact ⟨Classical.arbitrary A,fun hx => (h hx).elim⟩
    choose f hf using select
    let ψ : Plan X A := fun i => Nat.casesOn i (fun _ x => f x) π
    refine ⟨ψ,?_⟩
    intro x hx past
    rw [progress] at hx
    rw [reaches]
    rcases hx with done|step
    · exact Or.inl done
    · exact Or.inr ⟨step.1,(hf x step).1,fun o ho =>
        ⟨((hf x step).2 o ho).1,good _ ((hf x step).2 o ho).2 _⟩⟩

theorem reinforce_iff [Nonempty A] (n : ℕ) (x : X) :
    x ∈ basin lo hi n ↔ ∃ π, reaches lo hi n π [] x := by
  obtain ⟨π,h⟩ := sufficient lo hi n
  exact ⟨fun hx => ⟨π,h x hx []⟩,fun ⟨σ,hs⟩ => necessary lo hi n σ [] x hs⟩

theorem rank_iff [Nonempty A] (n : ℕ) (x : X) :
    IsLeast {i | ∃ π, reaches lo hi i π [] x} n ↔
      x ∈ basin lo hi n ∧ ∀ i < n, x ∉ basin lo hi i := by
  constructor
  · intro h
    exact ⟨(reinforce_iff lo hi n x).mpr h.1,fun i lt hx =>
      lt.not_ge (h.2 ((reinforce_iff lo hi i x).mp hx))⟩
  · rintro ⟨h,minimal⟩
    exact ⟨(reinforce_iff lo hi n x).mp h,fun i hx => le_of_not_gt fun lt =>
      minimal i lt ((reinforce_iff lo hi i x).mpr hx)⟩

theorem descends (x : X) (n : ℕ) (h : x ∈ basin lo hi (n+1)) (out : x ∉ hi.kernel) :
    ∃ a, lo.legal x a ∧ ∀ o, lo.possible x a o →
      lo.safe x a o ∧ lo.next x a o ∈ basin lo hi n := by
  rw [progress] at h
  exact (h.resolve_left out).2

variable [Fintype X]

theorem conservation [Nonempty A] (x : X) :
    (∃ n ≤ Fintype.card X, lo.layer n = lo.kernel) ∧
    ((∃ π, ∀ n, lo.survives π n [] x) ↔ x ∈ lo.kernel) ∧
    (∃ f : X → A, ∀ z ∈ lo.kernel, lo.legal z (f z) ∧ ∀ o, lo.possible z (f z) o →
      lo.safe z (f z) o ∧ lo.next z (f z) o ∈ lo.kernel) := by
  obtain ⟨n,le,h⟩ := lo.stabilizes
  exact ⟨⟨n,le.trans (card_le_univ _),Set.Subset.antisymm (lo.greatest h.subset)
    (fun _ hx => hx n)⟩,lo.winning_iff x,lo.stationary⟩

theorem preserve (nested : ∀ Z, hi.step Z ⊆ lo.step Z) (n : ℕ) :
    basin lo hi n ⊆ lo.kernel := by
  induction n with
  | zero => exact lo.greatest (hi.fixed.subset.trans (nested _))
  | succ n ih =>
    rw [basin]
    exact Set.union_subset ih ((lo.step_mono ih).trans lo.fixed.symm.subset)

end TST.V10.Trust
