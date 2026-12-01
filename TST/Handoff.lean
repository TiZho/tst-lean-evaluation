module

public import TST.Continuations

@[expose] public section

namespace TST.Handoff

open PartialObservation Continuations
variable {X Y U : Type*}

/-- Le transfert s'arrête sur une histoire observée. Les indices bornent
respectivement sa durée et la durée totale restante du service. -/
inductive Prefix (Y U : Type*) : Nat → Nat → Type _ where
  | handoff {l n} : Prefix Y U l n
  | act {l n} (u : U) (branch : Y → Prefix Y U l n) : Prefix Y U (l+1) (n+1)

variable (S : System X U) (obs : X → Y) (safe : X → Prop)

def compatible (I : X → Prop) (u : U) (y : Y) (z : X) : Prop :=
  obs z = y ∧ ∃ x, I x ∧ S.step x u z

/-- Le suffixe doit honorer le contrat pour *tous* les préfixes compatibles.
La transition est réinsérée dans l'histoire complète avec sa commande et son coût éventuel. -/
def residual (I : X → Prop) (task : X → History X U → Prop) (u : U)
    (z : X) (h : History X U) : Prop :=
  ∀ x, I x → S.step x u z → task x ((u,z)::h)

def Prepared : {l n : Nat} → Prefix Y U l n → (X → Prop) → (X → History X U → Prop) → Prop
  | _, n, .handoff, I, task => ∃ p : Policy Y U n, Resolves S obs I safe task p
  | _, _, .act u branch, I, task =>
    (∀ x, I x → safe x ∧ S.allowed x u) ∧
    ∀ y, (∃ z, compatible S obs I u y z) →
      Prepared (branch y) (compatible S obs I u y) (residual S I task u)

/-- La politique composée exécute bien la commande de transfert prescrite sur
chaque branche possible, jusqu'au temps d'arrêt. -/
def Follows : {l n : Nat} → Prefix Y U l n → Policy Y U n → (X → Prop) → Prop
  | _, _, .handoff, _, _ => True
  | _, _, .act u branch, .act v next, I => v = u ∧
    ∀ y, (∃ z, compatible S obs I u y z) → Follows (branch y) (next y) (compatible S obs I u y)

/-- Théorème 40.3. Un seul suffixe est choisi par histoire terminale observée.
Les états cachés compatibles doivent partager ce suffixe et son budget résiduel. -/
theorem transfer_then_service {l n} (prefixPlan : Prefix Y U l n)
    (I : X → Prop) (task : X → History X U → Prop) (ready : Prepared S obs safe prefixPlan I task) :
    ∃ p : Policy Y U n, Follows S obs prefixPlan p I ∧ Resolves S obs I safe task p := by
  classical
  induction prefixPlan generalizing I task with
  | handoff =>
    obtain ⟨p,win⟩ := ready
    exact ⟨p,trivial,win⟩
  | @act l n u branch ih =>
    obtain ⟨prefixSafe, continuations⟩ := ready
    have choices y (hy : ∃ z, compatible S obs I u y z) :=
      ih y _ _ (continuations y hy)
    let next (y : Y) : Policy Y U n :=
      if hy : ∃ z, compatible S obs I u y z then (choices y hy).choose else fill u n
    refine ⟨.act u next, ⟨rfl, ?_⟩, ?_⟩
    · intro y hy
      simpa only [next, dite_eq_left hy] using (choices y hy).choose_spec.1
    · intro x hx
      have future z (hz : S.step x u z) : compatible S obs I u (obs z) z :=
        ⟨rfl,x,hx,hz⟩
      have wins z (hz : S.step x u z) := (choices (obs z) ⟨z,future z hz⟩).choose_spec.2 z (future z hz)
      refine ⟨⟨(prefixSafe x hx).1, (prefixSafe x hx).2, ?_⟩, ?_⟩
      · intro z hz
        simpa only [next, dite_eq_left (show ∃ w, compatible S obs I u (obs z) w from ⟨z,future z hz⟩)]
          using (wins z hz).1
      · intro t run
        cases t with
        | nil => exact False.elim run
        | cons head tail =>
          obtain ⟨v,z⟩ := head
          obtain ⟨eq,_,step,rest⟩ := run
          subst v
          have possible : ∃ w, compatible S obs I u (obs z) w := ⟨z,future z step⟩
          rw [show next (obs z) = (choices (obs z) possible).choose by simp [next,possible]] at rest
          exact (wins z step).2 tail rest x hx step

end TST.Handoff
