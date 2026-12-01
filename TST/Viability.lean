module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace TST.Viability

universe s a
variable {X : Type s} {U : Type a}

/-- Jeu à état observé. Les successeurs énumèrent toutes les issues admissibles
après le choix de la commande, y compris lorsque plusieurs perturbations
conduisent au même état. -/
structure Game (X : Type s) (U : Type a) where
  moves : X → Finset U
  outcomes : X → U → Finset X
  moves_nonempty : ∀ x, (moves x).Nonempty
  outcomes_nonempty : ∀ x u, u ∈ moves x → (outcomes x u).Nonempty

variable (G : Game X U)

/-- Arbre de décision d'horizon fixé. La branche dépend de l'état suivant observé. -/
inductive Plan : Nat → X → Type (max s a) where
  | stop {x} : Plan 0 x
  | act {n x} (u : U) (legal : u ∈ G.moves x)
      (branch : ∀ y, y ∈ G.outcomes x u → Plan n y) : Plan (n + 1) x

variable [DecidableEq X] (safe : Finset X)

/-- Prédécesseur robuste dans le domaine sûr. -/
def pre (D : Finset X) : Finset X :=
  safe.filter fun x => ∃ u ∈ G.moves x, ∀ y ∈ G.outcomes x u, y ∈ D

theorem mem_pre {D : Finset X} {x : X} :
    x ∈ pre G safe D ↔ x ∈ safe ∧ ∃ u ∈ G.moves x, ∀ y ∈ G.outcomes x u, y ∈ D :=
  Finset.mem_filter

theorem pre_mono {D F : Finset X} (h : D ⊆ F) : pre G safe D ⊆ pre G safe F := by
  intro x hx
  obtain ⟨hs, u, hu, next⟩ := (mem_pre G safe).mp hx
  exact (mem_pre G safe).mpr ⟨hs, u, hu, fun y hy => h (next y hy)⟩

/-- Itération depuis une condition terminale. Le noyau et la récupération
utilisent la même récurrence avec deux conditions initiales différentes. -/
def layer (terminal : Finset X) : Nat → Finset X
  | 0 => terminal
  | n + 1 => pre G safe (layer terminal n)

/-- Tous les états avant l'échéance sont sûrs, et l'état terminal est dans la cible. -/
def Guarantees (terminal : Finset X) {n x} : Plan G n x → Prop
  | .stop => x ∈ terminal
  | .act u _ branch => x ∈ safe ∧ ∀ y (hy : y ∈ G.outcomes x u),
      Guarantees terminal (branch y hy)

/-- Équivalence entre calcul en arrière et politiques contingentes sur toutes les branches. -/
theorem mem_layer_iff_plan (terminal : Finset X) (n : Nat) (x : X) :
    x ∈ layer G safe terminal n ↔ ∃ p : Plan G n x, Guarantees G safe terminal p := by
  induction n generalizing x with
  | zero =>
    constructor
    · exact fun h => ⟨.stop, h⟩
    · rintro ⟨p, h⟩
      cases p
      exact h
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨hs, u, hu, next⟩ := (mem_pre G safe).mp h
      have plans y (hy : y ∈ G.outcomes x u) := (ih y).mp (next y hy)
      exact ⟨.act u hu (fun y hy => (plans y hy).choose),
        hs, fun y hy => (plans y hy).choose_spec⟩
    · rintro ⟨p, h⟩
      cases p with
      | act u hu branch =>
        exact (mem_pre G safe).mpr ⟨h.1, u, hu, fun y hy =>
          (ih y).mpr ⟨branch y hy, h.2 y hy⟩⟩

abbrev kernelAt := layer G safe safe

theorem kernel_decreasing (n : Nat) : kernelAt G safe (n+1) ⊆ kernelAt G safe n := by
  induction n with
  | zero => exact fun _ h => ((mem_pre G safe).mp h).1
  | succ n ih => exact pre_mono G safe ih

abbrev kernel := kernelAt G safe safe.card

omit [DecidableEq X] in
/-- Une itération décroissante sur un ensemble fini se stabilise au plus tard
à sa cardinalité, dès qu'une égalité entre couches se propage à la suivante. -/
theorem fixed_by_card (K : Nat → Finset X) (decr : ∀ n, K (n+1) ⊆ K n)
    (propagate : ∀ n, K (n+1) = K n → K (n+2) = K (n+1)) :
    K ((K 0).card + 1) = K (K 0).card := by
  have bound (n : Nat) : K (n+1) = K n ∨ (K (n+1)).card + (n+1) ≤ (K 0).card := by
    induction n with
    | zero =>
      by_cases eq : K 1 = K 0
      · exact Or.inl eq
      · have lt := Finset.card_lt_card (ssubset_of_subset_of_ne (decr 0) eq)
        exact Or.inr (Nat.succ_le_of_lt lt)
    | succ n ih =>
      rcases ih with prev | prev
      · exact Or.inl (propagate n prev)
      · by_cases eq : K (n+2) = K (n+1)
        · exact Or.inl eq
        · have lt := Finset.card_lt_card (ssubset_of_subset_of_ne (decr (n+1)) eq)
          right
          omega
  rcases bound (K 0).card with eq | tooMany
  · exact eq
  · omega

/-- Au plus |C| retraits stricts, y compris si C est vide. -/
theorem kernel_fixed : pre G safe (kernel G safe) = kernel G safe :=
  fixed_by_card (kernelAt G safe) (kernel_decreasing G safe) fun _ => congrArg (pre G safe)

/-- Tout domaine contrôlé invariant est contenu dans le noyau. -/
theorem kernel_greatest (D : Finset X) (inv : D ⊆ pre G safe D) : D ⊆ kernel G safe := by
  have allLayers (n : Nat) : D ⊆ kernelAt G safe n := by
    induction n with
    | zero => exact fun _ hx => ((mem_pre G safe).mp (inv hx)).1
    | succ n ih => exact fun _ hx => pre_mono G safe ih (inv hx)
  exact allLayers safe.card

abbrev Stationary := (x : X) → {u // u ∈ G.moves x}

def Preserves (π : Stationary G) (D : Finset X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ G.outcomes x (π x).val, y ∈ D

theorem stationary_of_invariant (D : Finset X) (inv : D ⊆ pre G safe D) :
    ∃ π : Stationary G, Preserves G π D := by
  classical
  have witness x (hx : x ∈ D) := ((mem_pre G safe).mp (inv hx)).2
  let π : Stationary G := fun x => if hx : x ∈ D then
    ⟨(witness x hx).choose, (witness x hx).choose_spec.1⟩ else
    ⟨(G.moves_nonempty x).choose, (G.moves_nonempty x).choose_spec⟩
  refine ⟨π, fun x hx y hy => (witness x hx).choose_spec.2 y ?_⟩
  simpa [π, hx] using hy

omit [DecidableEq X] in
theorem safe_forever {D : Finset X} {π : Stationary G} (hπ : Preserves G π D)
    (path : Nat → X) (start : path 0 ∈ D)
    (steps : ∀ n, path (n+1) ∈ G.outcomes (path n) (π (path n)).val) :
    ∀ n, path n ∈ D := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact hπ _ ih _ (steps n)

/-- Théorème 20.1. Une même politique stationnaire protège toutes les trajectoires
du plus grand domaine invariant, à tout instant. -/
theorem viable_forever :
    ∃ π : Stationary G, ∀ path : Nat → X, path 0 ∈ kernel G safe →
      (∀ n, path (n+1) ∈ G.outcomes (path n) (π (path n)).val) →
      ∀ n, path n ∈ safe := by
  have inv : kernel G safe ⊆ pre G safe (kernel G safe) := (kernel_fixed G safe).symm.subset
  obtain ⟨π, hπ⟩ := stationary_of_invariant G safe _ inv
  exact ⟨π, fun path start steps n =>
    ((mem_pre G safe).mp (inv (safe_forever G hπ path start steps n))).1⟩

/-- Exemple 20.2. L'accès à la perturbation future changerait les états gagnants. -/
theorem order_of_information :
    (∀ w : Bool, ∃ u : Bool, u = w) ∧ ¬ (∃ u : Bool, ∀ w : Bool, u = w) := by decide

end TST.Viability
