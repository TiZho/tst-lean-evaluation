module

public import TST.Simulation

@[expose] public section

namespace TST.PartialObservation

universe x y u
variable {X : Type x} {Y : Type y} {U : Type u}

def wholeCell (obs : X → Y) (P : X → Prop) (y : Y) : Prop :=
  ∀ x, obs x = y → P x

/-- Enveloppe de 37.5. Intersection des commandes et union des successeurs
observés sur la fibre entière. -/
def envelope (C : System X U) (obs : X → Y) : System Y U where
  allowed y u := (∃ x, obs x = y) ∧ wholeCell obs (fun x => C.allowed x u) y
  step y u y' := ∃ x z, obs x = y ∧ C.step x u z ∧ obs z = y'
  nonblocking y u h := by
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨z, step⟩ := C.nonblocking x u (h.2 x hx)
    exact ⟨obs z, x, z, hx, step, rfl⟩

private def currentObservation : Tracker Y Y Y U := ⟨id, fun _ _ y => y⟩

private theorem implement_current {n} (p : Policy Y U n) (y : Y) :
    implement currentObservation y p = p := by
  induction p generalizing y with
  | stop => rfl
  | act u branch ih =>
    exact congrArg (Policy.act u) (funext fun z => ih z z)

/-- Proposition 37.5. Le même arbre de commandes sur les observations garantit
sûreté et cible depuis chaque état de la cellule initiale. -/
theorem envelope_safe (C : System X U) (obs : X → Y) (safe target : X → Prop)
    {n} (p : Policy Y U n) (y : Y)
    (win : Wins (envelope C obs) id (wholeCell obs safe) (wholeCell obs target) p y) :
    ∀ x, obs x = y → Wins C obs safe target p x := by
  have sim : Simulation C (envelope C obs) obs currentObservation (fun x y => obs x = y) :=
    ⟨fun x _ _ h hu => hu.2 x h,
     fun x _ _ z h _ hz => ⟨⟨x, z, h, hz, rfl⟩, rfl⟩⟩
  intro x hx
  have result := transfer sim (fun z _ h cell => cell z h) (fun z _ h cell => cell z h)
    p hx win
  simpa only [implement_current] using result

end TST.PartialObservation
