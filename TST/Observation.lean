module

@[expose] public section

namespace TST.Observation

universe z e u
variable {Z : Type z} {E : Type e} {U : Type u}

/-- Observations effectivement réalisées. -/
def Image (φ : Z → E) := {y : E // ∃ z, φ z = y}

def observed (φ : Z → E) (z : Z) : Image φ := ⟨φ z, z, rfl⟩

/-- Une commande est disponible dans tous les états de la fibre observée. -/
def Command (φ : Z → E) (allow : Z → U → Prop) :=
  {p : Image φ × U // ∀ z, φ z = p.1.val → allow z p.2}

def SameCommands (φ : Z → E) (allow : Z → U → Prop) : Prop :=
  ∀ x y, φ x = φ y → ∀ u, allow x u ↔ allow y u

def toCommand {φ : Z → E} {allow : Z → U → Prop}
    (shared : SameCommands φ allow) (z : Z) (u : U) (hu : allow z u) :
    Command φ allow :=
  ⟨(observed φ z, u), fun x hx => (shared x z hx u).mpr hu⟩

/-- Proposition 37.4. La dynamique observée existe sur l'image de φ exactement
quand chaque commande commune préserve l'égalité des observations. -/
theorem deterministic_closure_iff (φ : Z → E) (allow : Z → U → Prop)
    (step : (z : Z) → (u : U) → allow z u → Z) (shared : SameCommands φ allow) :
    (∃ next : Command φ allow → Image φ,
      ∀ z u (hu : allow z u), next (toCommand shared z u hu) = observed φ (step z u hu)) ↔
    (∀ x y, φ x = φ y → ∀ u (hx : allow x u) (hy : allow y u),
      φ (step x u hx) = φ (step y u hy)) := by
  constructor
  · rintro ⟨next, commutes⟩ x y hxy u hx hy
    have same : toCommand shared x u hx = toCommand shared y u hy :=
      Subtype.ext (Prod.ext (Subtype.ext hxy) rfl)
    exact congrArg Subtype.val
      ((commutes x u hx).symm.trans ((congrArg next same).trans (commutes y u hy)))
  · intro stable
    -- Le choix ne porte que sur un représentant d'une observation réalisée.
    let representative (y : Image φ) : Z := Classical.choose y.property
    have represents (y : Image φ) : φ (representative y) = y.val :=
      Classical.choose_spec y.property
    let next (c : Command φ allow) : Image φ :=
      observed φ (step (representative c.val.1) c.val.2
        (c.property _ (represents c.val.1)))
    refine ⟨next, ?_⟩
    intro z u hu
    exact Subtype.ext (stable _ z (represents (observed φ z)) u _ hu)

/-- Contre-exemple de 37.4. Diviser par deux ne passe pas au quotient par la parité. -/
theorem parity_has_no_closed_step :
    ¬ ∃ next : Command (fun n : Nat => n % 2) (fun _ (_ : Unit) => True) →
          Image (fun n : Nat => n % 2),
      ∀ (n : Nat) (u : Unit) (h : True),
        next (toCommand (fun _ _ _ _ => Iff.rfl) n u h) = observed (fun k => k % 2) (n / 2) := by
  intro closed
  have stable := (deterministic_closure_iff (fun n : Nat => n % 2)
    (fun _ (_ : Unit) => True) (fun n _ _ => n / 2) (fun _ _ _ _ => Iff.rfl)).mp closed
  have impossible := stable 2 4 rfl () trivial trivial
  exact Nat.noConfusion impossible

end TST.Observation
