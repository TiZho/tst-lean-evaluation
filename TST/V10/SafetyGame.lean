module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.SafetyGame
open Finset

/-! Theorem 4.7. States are sufficient observable information states.
Each outcome determines a successor; transition safety covers the whole step. -/
structure Game (X A O : Type*) where
  allowed : Set X
  legal : X → A → Prop
  possible : X → A → O → Prop
  nonempty : ∀ x a, legal x a → ∃ o, possible x a o
  safe : X → A → O → Prop
  next : X → A → O → X

namespace Game
variable {X A O : Type*} (g : Game X A O)

def step (W : Set X) : Set X :=
  {x | x ∈ g.allowed ∧ ∃ a, g.legal x a ∧
    ∀ o, g.possible x a o → g.safe x a o ∧ g.next x a o ∈ W}

def layer : ℕ → Set X
  | 0 => g.allowed
  | n+1 => g.step (layer n)

theorem step_mono {U V : Set X} (sub : U ⊆ V) : g.step U ⊆ g.step V := by
  rintro x ⟨ok,a,legal,all⟩
  exact ⟨ok,a,legal,fun o h => ⟨(all o h).1,sub (all o h).2⟩⟩

theorem decreasing (n : ℕ) : g.layer (n+1) ⊆ g.layer n := by
  induction n with
  | zero => exact fun _ hx => hx.1
  | succ n ih => exact g.step_mono ih

def kernel : Set X := {x | ∀ n, x ∈ g.layer n}

theorem greatest {W : Set X} (closed : W ⊆ g.step W) : W ⊆ g.kernel := by
  intro x hx n
  induction n generalizing x with
  | zero => exact (closed hx).1
  | succ n ih => exact g.step_mono (fun _ hw => ih hw) (closed hx)

variable [Fintype X]

open scoped Classical in
theorem stabilizes :
    ∃ n ≤ g.allowed.toFinset.card, g.layer n = g.layer (n+1) := by
  classical
  by_contra no
  have count (n : ℕ) (hn : n ≤ g.allowed.toFinset.card + 1) :
      (g.layer n).toFinset.card + n ≤ g.allowed.toFinset.card := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have lt : (g.layer (k+1)).toFinset ⊂ (g.layer k).toFinset := by
        refine ⟨fun x hx => Set.mem_toFinset.mpr (g.decreasing k (Set.mem_toFinset.mp hx)),?_⟩
        intro rev
        apply no
        exact ⟨k,by omega,Set.Subset.antisymm
          (fun x hx => Set.mem_toFinset.mp (rev (Set.mem_toFinset.mpr hx))) (g.decreasing k)⟩
      have := Finset.card_lt_card lt
      specialize ih (by omega)
      omega
  have := count _ (le_refl _)
  omega

theorem fixed : g.kernel = g.step g.kernel := by
  obtain ⟨n,_,same⟩ := g.stabilizes
  have eq : g.kernel = g.layer n :=
    Set.Subset.antisymm (fun _ h => h n) (g.greatest (W:=g.layer n) same.subset)
  rw [eq]
  exact same

theorem stationary [Nonempty A] :
    ∃ f : X → A, ∀ x ∈ g.kernel, g.legal x (f x) ∧ ∀ o,
      g.possible x (f x) o → g.safe x (f x) o ∧ g.next x (f x) o ∈ g.kernel := by
  classical
  have chooseAt (x : X) : ∃ a, x ∈ g.kernel → g.legal x a ∧ ∀ o,
      g.possible x a o → g.safe x a o ∧ g.next x a o ∈ g.kernel := by
    by_cases h : x ∈ g.kernel
    · obtain ⟨a,ok⟩ := (show x ∈ g.step g.kernel from g.fixed ▸ h).2
      exact ⟨a,fun _ => ok⟩
    exact ⟨Classical.arbitrary A,fun hx => (h hx).elim⟩
  exact Classical.axiomOfChoice chooseAt

/-- The strategy sees past and current information states, never the
unobserved outcome. All outcomes must satisfy the transition contract. -/
def survives (π : List X → X → A) : ℕ → List X → X → Prop
  | 0, _, x => x ∈ g.allowed
  | n+1, past, x => x ∈ g.allowed ∧ g.legal x (π past x) ∧ ∀ o,
      g.possible x (π past x) o → g.safe x (π past x) o ∧
        survives π n (x :: past) (g.next x (π past x) o)

theorem winning_iff [Nonempty A] (x : X) :
    (∃ π, ∀ n, g.survives π n [] x) ↔ x ∈ g.kernel := by
  constructor
  · rintro ⟨π,all⟩ n
    suffices ∀ y past, g.survives π n past y → y ∈ g.layer n from this x [] (all n)
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro y past h
      rw [survives] at h
      exact ⟨h.1,π past y,h.2.1,fun o ok =>
        ⟨(h.2.2 o ok).1,ih _ _ (h.2.2 o ok).2⟩⟩
  · intro hx
    obtain ⟨f,good⟩ := g.stationary
    refine ⟨fun _ => f,fun n => ?_⟩
    suffices ∀ y ∈ g.kernel, ∀ past, g.survives (fun _ => f) n past y from this x hx []
    induction n with
    | zero => exact fun _ h _ => h 0
    | succ n ih =>
      intro y hy past
      rw [survives]
      exact ⟨hy 0,(good y hy).1,fun o ok =>
        ⟨((good y hy).2 o ok).1,ih _ ((good y hy).2 o ok).2 _⟩⟩

end Game
end TST.V10.SafetyGame
