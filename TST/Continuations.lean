module

public import TST.Simulation
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace TST.Continuations

open PartialObservation
variable {X Y U : Type*}

/-- L'état initial est indiqué séparément. Chaque transition enregistre
la commande réellement choisie et son état d'arrivée. -/
abbrev History (X U : Type*) := List (U × X)

def Runs (S : System X U) (obs : X → Y) {n} (p : Policy Y U n)
    (x : X) (h : History X U) : Prop :=
  match p, h with
  | .stop, [] => True
  | .act u branch, (v, z) :: tail =>
    v = u ∧ S.allowed x u ∧ S.step x u z ∧ Runs S obs (branch (obs z)) z tail
  | _, _ => False

def lastState (x : X) : History X U → X
  | [] => x
  | (_,z) :: tail => lastState z tail

/-- Une cible terminale peut servir de moniteur pour une propriété de trace
si sa valeur au dernier état en donne exactement la vérité. -/
theorem wins_iff_terminal_runs (S : System X U) (obs : X → Y) (safe target : X → Prop)
    {n} (p : Policy Y U n) (x : X) :
    Wins S obs safe target p x ↔ Wins S obs safe (fun _ => True) p x ∧
      ∀ h, Runs S obs p x h → target (lastState x h) := by
  induction p generalizing x with
  | stop =>
    constructor
    · intro w
      refine ⟨⟨w.1,trivial⟩, ?_⟩
      intro h run
      cases h with
      | nil => exact w.2
      | cons => exact False.elim run
    · exact fun ⟨w,check⟩ => ⟨w.1,check [] trivial⟩
  | act u f ih =>
    constructor
    · rintro ⟨hs, legal, next⟩
      have cont z (hz : S.step x u z) := (ih (obs z) z).mp (next z hz)
      refine ⟨⟨hs,legal,fun z hz => (cont z hz).1⟩, ?_⟩
      intro h run
      cases h with
      | nil => exact False.elim run
      | cons edge tail => exact (cont edge.2 run.2.2.1).2 tail run.2.2.2
    · rintro ⟨w,check⟩
      refine ⟨w.1,w.2.1, fun z hz => (ih (obs z) z).mpr ⟨w.2.2 z hz,?_⟩⟩
      intro tail valid
      exact check ((u,z)::tail) ⟨rfl,w.2.1,hz,valid⟩

/-- Définition 38.1. Une même politique légale assure les contraintes protégées
et la tâche sur toutes les histoires compatibles avec l'information initiale. -/
def Resolves (S : System X U) (obs : X → Y) (initial safe : X → Prop)
    (task : X → History X U → Prop) {n} (p : Policy Y U n) : Prop :=
  ∀ x, initial x → Wins S obs safe (fun _ => True) p x ∧
    ∀ h, Runs S obs p x h → task x h

def fill (u : U) : (n : Nat) → Policy Y U n
  | 0 => .stop
  | n+1 => .act u fun _ => fill u n

end TST.Continuations
