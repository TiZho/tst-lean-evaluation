module

public import TST.Refinement
public import TST.Recovery
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace TST.ContinuationExamples

open PartialObservation Viability

/-- Le successeur enregistre si la commande a prédit la perturbation. -/
def prediction : System Bool Bool where
  allowed _ _ := True
  step _ u z := ∃ w : Bool, z = (u == w)
  nonblocking _ u _ := ⟨_,u,rfl⟩

theorem anticipation_changes_outcome :
    (∀ w : Bool, ∃ u : Bool, (u == w) = true) ∧
    ¬ ∃ p : Policy Bool Bool 1, Wins prediction id (fun _ => True) (· = true) p true := by
  refine ⟨fun w => ⟨w, by cases w <;> rfl⟩, ?_⟩
  rintro ⟨p,h⟩
  cases p with
  | act u f =>
    have bad : prediction.step true u false := ⟨!u, by cases u <;> rfl⟩
    have loses := h.2.2 false bad
    change Wins prediction id (fun _ => True) (· = true) (f false) false at loses
    cases eq : f false
    rw [eq] at loses
    exact Bool.noConfusion loses.2

/-- Un successeur préserve l'état, l'autre minore la consommation. -/
theorem separate_witnesses :
    let related := fun y : Bool => y = true
    let charge := fun y : Bool => if y then 0 else 2
    (∃ y, related y) ∧ (∃ y, 1 ≤ charge y) ∧ ¬ ∃ y, related y ∧ 1 ≤ charge y := by decide

abbrev QueueState := Nat × Nat

def arrival (x : QueueState) (service noise : Nat) : QueueState :=
  (x.1 + noise - service, x.2 - service)

def queue : Game QueueState Nat where
  moves x := (Finset.range 3).filter (· ≤ x.2)
  outcomes x s := {arrival x s 0, arrival x s 1}
  moves_nonempty x := ⟨0, by simp⟩
  outcomes_nonempty x s _ := ⟨arrival x s 0, by simp⟩

def safe : Finset QueueState := (Finset.range 4).product (Finset.range 5)
def target : Finset QueueState := ({0} : Finset Nat).product (Finset.range 5)
def potential (x : QueueState) : Rat := (x.1 : Rat)^2 / 2

private theorem terminal_implies_hit {n x} (p : Plan queue n x)
    (win : Guarantees queue safe target p) : HitsBy queue safe target p := by
  induction p with
  | stop => exact win
  | act _ _ _ ih => exact Or.inr ⟨win.1,fun y hy => ih y hy (win.2 y hy)⟩

private theorem no_reserve (n : Nat) (p : Plan queue n (2,0)) : ¬ HitsBy queue safe target p := by
  induction n with
  | zero =>
    cases p
    exact (by decide : (2,0) ∉ target)
  | succ n ih =>
    cases p with
    | act s legal f =>
      have zero : s = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp legal).2
      subst s
      have same : (2,0) ∈ queue.outcomes (2,0) 0 :=
        Finset.mem_insert_self _ _
      intro h
      rcases h with hit | ⟨_,next⟩
      · exact (by decide : (2,0) ∉ target) hit
      · exact ih (f _ same) (next _ same)

/-- Exemple 39.3. Les arrivées 0 et 1 se réalisent après la commande. L'arrêt
à la cible est autorisé, même en l'absence d'une politique de maintien. -/
theorem same_potential_different_continuations :
    potential (2,0) = potential (2,4) ∧
    (¬ ∃ p : Plan queue 2 (2,0), HitsBy queue safe target p) ∧
    (∃ p : Plan queue 2 (2,4), HitsBy queue safe target p) := by
  have reached : (2,4) ∈ layer queue safe target 2 := by decide
  obtain ⟨p,win⟩ := (mem_layer_iff_plan queue safe target 2 (2,4)).mp reached
  exact ⟨rfl,fun ⟨q,h⟩ => no_reserve 2 q h, p,terminal_implies_hit p win⟩

/-- Deux commandes binaires produisent exactement les deux services demandés.
Dans la réalisation partagée, servir les deux simultanément est interdit. -/
def servers (shared : Bool) : System (Bool × Bool) (Bool × Bool) where
  allowed _ u := shared = false ∨ ¬ (u.1 = true ∧ u.2 = true)
  step _ u next := next = u
  nonblocking _ u _ := ⟨u,rfl⟩

theorem shared_capacity :
    let b := (false,false)
    (servers true).allowed b (true,false) ∧ (servers true).allowed b (false,true) ∧
    ¬ Refinement.Local (servers false) (servers true) Eq (fun _ _ _ _ _ _ => True) := by
  refine ⟨by simp [servers], by simp [servers], ?_⟩
  intro cert
  obtain ⟨v, legal, next⟩ := cert (false,false) (false,false) rfl (true,true) (Or.inl rfl)
  obtain ⟨y, step, rel, _⟩ := next v rfl
  change y = (true,true) at step
  subst y
  subst v
  simp [servers] at legal

end TST.ContinuationExamples
