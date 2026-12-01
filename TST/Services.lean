module

public import TST.Continuations
public import Mathlib.Logic.Relation

@[expose] public section

namespace TST.Services

open PartialObservation Continuations

section Modes
variable {Q : Type*} {Z : Q → Type*}

/-- Un flot peut se terminer en tout point intermédiaire de son intervalle.
Un reset fait partie des transitions seulement lorsque sa garde est satisfaite. -/
inductive ModalStep (flow : ∀ q, Z q → Z q → Prop)
    (guard : ∀ q (_ : Q), Z q → Prop) (reset : ∀ q q', Z q → Z q' → Prop) :
    (Σ q, Z q) → (Σ q, Z q) → Prop where
  | flow {q x y} : flow q x y → ModalStep flow guard reset ⟨q,x⟩ ⟨q,y⟩
  | jump {q q' x y} : guard q q' x → reset q q' x y →
      ModalStep flow guard reset ⟨q,x⟩ ⟨q',y⟩

/-- Proposition 40.1. Sur l'horizon d'existence, la décomposition finie en
segments de flot et sauts exprime ici l'hypothèse de non-accumulation. -/
theorem modal_invariance {flow guard reset} (K : ∀ q, Z q → Prop)
    (flows : ∀ q x y, K q x → flow q x y → K q y)
    (jumps : ∀ q q' x y, K q x → guard q q' x → reset q q' x y → K q' y)
    {Time : Type*} (path : Time → Σ q, Z q) (start : Σ q, Z q) (initial : K start.1 start.2)
    (segments : ∀ t, Relation.ReflTransGen (ModalStep flow guard reset) start (path t)) :
    ∀ t, K (path t).1 (path t).2 := by
  have preserve {z : Σ q, Z q} (h : Relation.ReflTransGen (ModalStep flow guard reset) start z) :
      K z.1 z.2 := by
    induction h with
    | refl => exact initial
    | tail _ step ih =>
      cases step with
      | flow h => exact flows _ _ _ ih h
      | jump g r => exact jumps _ _ _ _ ih g r
  exact fun t => preserve (segments t)
end Modes

variable {X Y U : Type*} {S : System X U} {obs : X → Y}

/-- Proposition 40.2. La même politique sert le niveau plus faible depuis tous
les états compatibles, à horizon et contraintes protégées identiques. -/
theorem service_monotone {I safe : X → Prop} {strong weak : X → History X U → Prop}
    (weaken : ∀ x h, strong x h → weak x h) {n}
    (win : ∃ p : Policy Y U n, Resolves S obs I safe strong p) :
    ∃ p : Policy Y U n, Resolves S obs I safe weak p := by
  obtain ⟨p,hp⟩ := win
  exact ⟨p,fun x hx => ⟨(hp x hx).1,fun t run => weaken x t ((hp x hx).2 t run)⟩⟩

/-- Filtre robuste d'une commande, avec obligation sur les états intermédiaires. -/
def Admitted (S : System X U) (K safe : X → Prop) (tube : X → U → X → X → Prop)
    (x : X) (u : U) : Prop :=
  S.allowed x u ∧ ∀ z, S.step x u z → K z ∧ ∀ w, tube x u z w → safe w

/-- Proposition 40.4. Les commandes peuvent être reclassées à chaque instant.
La trajectoire reste dans K et chaque tube réalisé satisfait la sûreté. -/
theorem filtering_before_ranking {K safe : X → Prop} {tube : X → U → X → X → Prop}
    (path : Nat → X) (command : Nat → U) (initial : K (path 0))
    (select : ∀ k, K (path k) → Admitted S K safe tube (path k) (command k))
    (steps : ∀ k, S.step (path k) (command k) (path (k+1))) :
    ∀ k, K (path k) ∧ S.allowed (path k) (command k) ∧
      ∀ w, tube (path k) (command k) (path (k+1)) w → safe w := by
  have inside (k : Nat) : K (path k) := by
    induction k with
    | zero => exact initial
    | succ k ih => exact ((select k ih).2 _ (steps k)).1
  intro k
  have accepted := select k (inside k)
  exact ⟨inside k, accepted.1, (accepted.2 _ (steps k)).2⟩

end TST.Services
