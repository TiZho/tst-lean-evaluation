module

@[expose] public section

namespace TST.PartialObservation

universe x a m y u

/-- Système à commandes admissibles et transitions ensemblistes. -/
structure System (X : Type x) (U : Type u) where
  allowed : X → U → Prop
  step : X → U → X → Prop
  nonblocking : ∀ x u, allowed x u → ∃ z, step x u z

/-- La commande précède la nouvelle observation. La sous-politique peut dépendre
de tout le préfixe, déjà encodé par la branche qui y conduit. -/
inductive Policy (Y : Type y) (U : Type u) : Nat → Type (max y u) where
  | stop : Policy Y U 0
  | act {n} (command : U) (branch : Y → Policy Y U n) : Policy Y U (n+1)

variable {X : Type x} {A : Type a} {M : Type m} {Y : Type y} {U : Type u}

def Wins (S : System X U) (observe : X → Y) (safe target : X → Prop)
    {n} (p : Policy Y U n) (x : X) : Prop :=
  match p with
  | .stop => safe x ∧ target x
  | .act u branch => safe x ∧ S.allowed x u ∧
      ∀ z, S.step x u z → Wins S observe safe target (branch (observe z)) z

/-- La mémoire peut contenir toute l'histoire accessible. Sa mise à jour reçoit
seulement la commande déjà choisie et la nouvelle observation. -/
structure Tracker (M : Type m) (A : Type a) (Y : Type y) (U : Type u) where
  estimate : M → A
  update : M → U → Y → M

def implement (T : Tracker M A Y U) (mem : M) {n} (p : Policy A U n) : Policy Y U n :=
  match p with
  | .stop => .stop
  | .act u branch => .act u fun y =>
      let next := T.update mem u y
      implement T next (branch (T.estimate next))

/-- Certificat de simulation, incluant la réalisation causale du témoin abstrait.
La relation peut également porter sur la mémoire nécessaire à ce maintien. -/
structure Simulation (C : System X U) (B : System A U) (obs : X → Y)
    (T : Tracker M A Y U) (rel : X → M → Prop) : Prop where
  command : ∀ x mem u, rel x mem → B.allowed (T.estimate mem) u → C.allowed x u
  follow : ∀ x mem u z, rel x mem → B.allowed (T.estimate mem) u → C.step x u z →
    B.step (T.estimate mem) u (T.estimate (T.update mem u (obs z))) ∧
      rel z (T.update mem u (obs z))

variable {C : System X U} {B : System A U} {obs : X → Y}
    {T : Tracker M A Y U} {rel : X → M → Prop}

/-- Théorème 20.6. Une politique robuste abstraite se réalise, avec le même
horizon, en utilisant seulement les observations autorisées et la mémoire. -/
theorem transfer (sim : Simulation C B obs T rel)
    {safe target : X → Prop} {safeA targetA : A → Prop}
    (hs : ∀ x mem, rel x mem → safeA (T.estimate mem) → safe x)
    (ht : ∀ x mem, rel x mem → targetA (T.estimate mem) → target x)
    {n} (p : Policy A U n) {x mem} (related : rel x mem)
    (win : Wins B id safeA targetA p (T.estimate mem)) :
    Wins C obs safe target (implement T mem p) x := by
  induction p generalizing x mem with
  | stop => exact ⟨hs _ _ related win.1, ht _ _ related win.2⟩
  | act u branch ih =>
    obtain ⟨safeNow, allowed, next⟩ := win
    refine ⟨hs _ _ related safeNow, sim.command _ _ _ related allowed, ?_⟩
    intro z hz
    obtain ⟨stepA, paired⟩ := sim.follow _ _ _ _ related allowed hz
    exact ih _ paired (next _ stepA)

/-- Mémoire calculée le long d'une suite d'observations sous une loi stationnaire. -/
def memoryAt (T : Tracker M A Y U) (control : A → U) (initial : M)
    (observations : Nat → Y) : Nat → M
  | 0 => initial
  | n+1 =>
    let mem := memoryAt T control initial observations n
    T.update mem (control (T.estimate mem)) (observations (n+1))

/-- Version indéfinie de 20.6 pour un domaine abstrait contrôlé invariant. -/
theorem transfer_invariant (sim : Simulation C B obs T rel)
    {inv : A → Prop} {safe : X → Prop} (control : A → U)
    (valid : ∀ a, inv a → B.allowed a (control a))
    (closed : ∀ a b, inv a → B.step a (control a) b → inv b)
    (protect : ∀ x mem, rel x mem → inv (T.estimate mem) → safe x)
    (path : Nat → X) (initial : M) (start : rel (path 0) initial)
    (inside : inv (T.estimate initial))
    (steps : ∀ n, C.step (path n)
      (control (T.estimate (memoryAt T control initial (obs ∘ path) n))) (path (n+1))) :
    ∀ n, safe (path n) ∧ C.allowed (path n)
      (control (T.estimate (memoryAt T control initial (obs ∘ path) n))) := by
  let mem := memoryAt T control initial (obs ∘ path)
  have paired (n : Nat) : rel (path n) (mem n) ∧ inv (T.estimate (mem n)) := by
    induction n with
    | zero => exact ⟨start, inside⟩
    | succ n ih =>
      obtain ⟨next, related⟩ := sim.follow _ _ _ _ ih.1 (valid _ ih.2) (steps n)
      exact ⟨related, closed _ _ ih.2 next⟩
  intro n
  exact ⟨protect _ _ (paired n).1 (paired n).2,
    sim.command _ _ _ (paired n).1 (valid _ (paired n).2)⟩

end TST.PartialObservation
