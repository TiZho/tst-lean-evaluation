module

public import TST.Viability
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace TST.Viability

variable {X U : Type*} [DecidableEq X] (G : Game X U) (safe target : Finset X)

theorem recovery_increasing (inv : target ⊆ pre G safe target) (n : Nat) :
    layer G safe target n ⊆ layer G safe target (n+1) := by
  induction n with
  | zero => exact inv
  | succ n ih => exact pre_mono G safe ih

theorem recovery_in_kernel (inv : target ⊆ pre G safe target) (n : Nat) :
    layer G safe target n ⊆ kernel G safe := by
  induction n with
  | zero => exact kernel_greatest G safe target inv
  | succ n ih =>
    exact fun _ hx => (kernel_fixed G safe) ▸ (pre_mono G safe ih hx)

/-- Arrêt à la première visite de la cible. Avant cette visite, chaque branche
doit rester sûre. À l'horizon zéro l'état courant doit déjà être dans la cible. -/
def HitsBy {n x} : Plan G n x → Prop
  | .stop => x ∈ target
  | .act u _ branch => x ∈ target ∨ (x ∈ safe ∧
      ∀ y (hy : y ∈ G.outcomes x u), HitsBy (branch y hy))

/-- Théorème 20.3, partie atteinte. Sous invariance robuste de la cible, la couche
à l'horizon n caractérise exactement l'existence d'un plan d'atteinte avant ou à n. -/
theorem recovery_iff_hitsBy (inv : target ⊆ pre G safe target) (n : Nat) (x : X) :
    x ∈ layer G safe target n ↔ ∃ p : Plan G n x, HitsBy G safe target p := by
  have within (k : Nat) : target ⊆ layer G safe target k := by
    induction k with
    | zero => exact fun _ hx => hx
    | succ k ih => exact fun _ hx => recovery_increasing G safe target inv k (ih hx)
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
        Or.inr ⟨hs, fun y hy => (plans y hy).choose_spec⟩⟩
    · rintro ⟨p, h⟩
      cases p with
      | act u hu branch =>
        rcases h with hit | ⟨hs, next⟩
        · exact within (n+1) hit
        · exact (mem_pre G safe).mpr ⟨hs, u, hu, fun y hy =>
            (ih y).mpr ⟨branch y hy, next y hy⟩⟩

/-- La politique de maintien se choisit une fois pour toute la cible. Elle peut
prendre le relais dès la première visite sur chacune des branches du plan. -/
theorem reach_then_stay (inv : target ⊆ pre G safe target) :
    ∃ π : Stationary G,
      (∀ path : Nat → X, path 0 ∈ target →
        (∀ k, path (k+1) ∈ G.outcomes (path k) (π (path k)).val) →
        ∀ k, path k ∈ target) ∧
      ∀ n x, x ∈ layer G safe target n ↔ ∃ p : Plan G n x, HitsBy G safe target p := by
  obtain ⟨π, hπ⟩ := stationary_of_invariant G safe target inv
  exact ⟨π, safe_forever G hπ, recovery_iff_hitsBy G safe target inv⟩

/-- Plus petit horizon uniforme. La valeur none représente +∞. -/
noncomputable def recoveryRank (x : X) : Option Nat := by
  classical
  exact if h : ∃ n, x ∈ layer G safe target n then some (Nat.find h) else none

theorem rank_eq_none_iff (x : X) :
    recoveryRank G safe target x = none ↔ ∀ n, x ∉ layer G safe target n := by
  classical
  by_cases h : ∃ n, x ∈ layer G safe target n
  · simp [recoveryRank, h, ← not_exists]
  · simp [recoveryRank, h]
    exact fun n hn => h ⟨n, hn⟩

theorem rank_eq_some_iff (x : X) (n : Nat) :
    recoveryRank G safe target x = some n ↔
      x ∈ layer G safe target n ∧ ∀ m < n, x ∉ layer G safe target m := by
  classical
  constructor
  · intro eq
    unfold recoveryRank at eq
    split at eq
    next h =>
      cases Option.some.inj eq
      exact ⟨Nat.find_spec h, fun _ => Nat.find_min h⟩
    next => contradiction
  · rintro ⟨hn, minimal⟩
    have h : ∃ k, x ∈ layer G safe target k := ⟨n, hn⟩
    have lower : n ≤ Nat.find h := le_of_not_gt fun lt => minimal _ lt (Nat.find_spec h)
    simp [recoveryRank, h, Nat.le_antisymm (Nat.find_min' h hn) lower]

/-- Une seule commande diminue le rang pour tous les successeurs admissibles. -/
theorem rank_decreases {x : X} {n : Nat} (h : recoveryRank G safe target x = some (n+1)) :
    ∃ u ∈ G.moves x, ∀ y ∈ G.outcomes x u,
      ∃ k ≤ n, recoveryRank G safe target y = some k := by
  classical
  obtain ⟨_, u, hu, next⟩ := (mem_pre G safe).mp ((rank_eq_some_iff G safe target x (n+1)).mp h).1
  refine ⟨u, hu, fun y hy => ?_⟩
  have existsHorizon : ∃ k, y ∈ layer G safe target k := ⟨n, next y hy⟩
  exact ⟨Nat.find existsHorizon, Nat.find_min' existsHorizon (next y hy),
    (rank_eq_some_iff G safe target y _).mpr
      ⟨Nat.find_spec existsHorizon, fun _ => Nat.find_min existsHorizon⟩⟩

end TST.Viability
