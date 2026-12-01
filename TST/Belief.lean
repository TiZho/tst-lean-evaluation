module

public import TST.Simulation
public import TST.Viability
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace TST.PartialObservation.Belief

open TST.Viability (Game)
variable {X U Y : Type*} [DecidableEq X] [DecidableEq U] [DecidableEq Y]
    (G : Game X U) (obs : X → Y)

def concrete : System X U :=
  ⟨fun x u => u ∈ G.moves x, fun x u z => z ∈ G.outcomes x u, G.outcomes_nonempty⟩

/-- Une croyance vide ou dépourvue de commande commune ne fournit aucun témoin. -/
def common (b : Finset X) : Finset U :=
  (b.biUnion G.moves).filter fun u => ∀ x ∈ b, u ∈ G.moves x

omit [DecidableEq X] in
theorem mem_common {b : Finset X} (hb : b.Nonempty) (u : U) :
    u ∈ common G b ↔ ∀ x ∈ b, u ∈ G.moves x := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun legal => ?_⟩
  obtain ⟨x, hx⟩ := hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, legal x hx⟩, legal⟩

def post (b : Finset X) (u : U) := b.biUnion fun x => G.outcomes x u

def observations (b : Finset X) (u : U) := (post G b u).image obs

def update (b : Finset X) (u : U) (y : Y) :=
  (post G b u).filter fun z => obs z = y

omit [DecidableEq U] in
theorem mem_update {b : Finset X} {u : U} {y : Y} {z : X} :
    z ∈ update G obs b u y ↔ (∃ x ∈ b, z ∈ G.outcomes x u) ∧ obs z = y := by
  simp only [update, post, Finset.mem_filter, Finset.mem_biUnion]

omit [DecidableEq U] in
theorem possible_iff {b : Finset X} {u : U} {y : Y} :
    y ∈ observations G obs b u ↔ (update G obs b u y).Nonempty := by
  constructor
  · intro h
    obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp h
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, eq⟩⟩
  · rintro ⟨z, hz⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mp hz⟩

def cells (safe : Finset X) : Finset (Finset X) := safe.powerset.erase ∅

theorem mem_cells {safe b : Finset X} : b ∈ cells safe ↔ b.Nonempty ∧ b ⊆ safe := by
  simp only [cells, Finset.mem_erase, Finset.nonempty_iff_ne_empty, Finset.mem_powerset]

theorem card_cells (safe : Finset X) : (cells safe).card = 2 ^ safe.card - 1 := by
  rw [cells, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]

variable (safe : Finset X)

def pre (D : Finset (Finset X)) : Finset (Finset X) :=
  (cells safe).filter fun b => ∃ u ∈ common G b,
    ∀ y ∈ observations G obs b u, update G obs b u y ∈ D

def layer : Nat → Finset (Finset X)
  | 0 => cells safe
  | n+1 => pre G obs safe (layer n)

/-- Plan de remplissage des branches impossibles d'un arbre total. -/
private def repeatCommand (u : U) : (n : Nat) → Policy Y U n
  | 0 => .stop
  | n+1 => .act u fun _ => repeatCommand u n

/-- Théorème 20.5. Un seul plan sur les observations doit gagner depuis tous
les états de la croyance initiale. Il peut distinguer les branches après observation. -/
theorem viable_iff_policy (n : Nat) (b : Finset X) :
    b ∈ layer G obs safe n ↔ b.Nonempty ∧ ∃ p : Policy Y U n,
      ∀ x ∈ b, Wins (concrete G) obs (· ∈ safe) (fun _ => True) p x := by
  classical
  induction n generalizing b with
  | zero =>
    constructor
    · intro h
      obtain ⟨ne, hs⟩ := mem_cells.mp h
      exact ⟨ne, .stop, fun _ hx => ⟨hs hx, trivial⟩⟩
    · rintro ⟨ne, p, win⟩
      cases p
      exact mem_cells.mpr ⟨ne, fun x hx => (win x hx).1⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨cell, u, hu, next⟩ := Finset.mem_filter.mp h
      obtain ⟨ne, hs⟩ := mem_cells.mp cell
      have plans y (hy : y ∈ observations G obs b u) := ((ih _).mp (next y hy)).2
      let branch (y : Y) : Policy Y U n :=
        if hy : y ∈ observations G obs b u then (plans y hy).choose else repeatCommand u n
      refine ⟨ne, .act u branch, fun x hx => ⟨hs hx, (mem_common G ne u).mp hu x hx, ?_⟩⟩
      intro z hz
      have actual := (mem_update G obs).mpr ⟨⟨x, hx, hz⟩, rfl⟩
      have possible := (possible_iff G obs).mpr ⟨z, actual⟩
      simpa only [branch, dite_eq_left possible] using (plans _ possible).choose_spec z actual
    · rintro ⟨ne, p, win⟩
      cases p with
      | act u branch =>
        refine Finset.mem_filter.mpr ⟨mem_cells.mpr ⟨ne, fun x hx => (win x hx).1⟩,
          u, (mem_common G ne u).mpr (fun x hx => (win x hx).2.1), ?_⟩
        intro y hy
        refine (ih _).mpr ⟨(possible_iff G obs).mp hy, branch y, ?_⟩
        intro z hz
        obtain ⟨⟨x, hx, step⟩, rfl⟩ := (mem_update G obs).mp hz
        exact (win x hx).2.2 z step

theorem pre_mono {D F : Finset (Finset X)} (h : D ⊆ F) :
    pre G obs safe D ⊆ pre G obs safe F := by
  intro b hb
  obtain ⟨cell, u, hu, next⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨cell, u, hu, fun y hy => h (next y hy)⟩

theorem decreasing (n : Nat) : layer G obs safe (n+1) ⊆ layer G obs safe n := by
  induction n with
  | zero => exact fun _ h => (Finset.mem_filter.mp h).1
  | succ n ih => exact pre_mono G obs safe ih

abbrev kernel := layer G obs safe (cells safe).card

theorem fixed : pre G obs safe (kernel G obs safe) = kernel G obs safe :=
  Viability.fixed_by_card (layer G obs safe) (decreasing G obs safe)
    fun _ => congrArg (pre G obs safe)

theorem kernel_iff_all_horizons (b : Finset X) :
    b ∈ kernel G obs safe ↔ ∀ n, b ∈ layer G obs safe n := by
  constructor
  · intro hb n
    have inPre := (fixed G obs safe).symm.subset
    have included (k : Nat) : kernel G obs safe ⊆ layer G obs safe k := by
      induction k with
      | zero => exact fun _ h => (Finset.mem_filter.mp (inPre h)).1
      | succ k ih => exact fun _ h => pre_mono G obs safe ih (inPre h)
    exact included n hb
  · exact fun h => h (cells safe).card

/-- Au point fixe, la même règle sur les croyances fournit une commande
commune et un successeur viable pour chaque observation possible. -/
theorem invariant_policy :
    ∃ π : {b // b ∈ kernel G obs safe} → U,
      ∀ b, (b.val.Nonempty ∧ b.val ⊆ safe) ∧
        (∀ x ∈ b.val, π b ∈ G.moves x) ∧
        ∀ y ∈ observations G obs b.val (π b), update G obs b.val (π b) y ∈ kernel G obs safe := by
  have inPre (b : {b // b ∈ kernel G obs safe}) : b.val ∈ pre G obs safe (kernel G obs safe) :=
    (fixed G obs safe).symm ▸ b.property
  have chooseMove b := (Finset.mem_filter.mp (inPre b)).2
  refine ⟨fun b => (chooseMove b).choose, fun b => ?_⟩
  have cell := mem_cells.mp (Finset.mem_filter.mp (inPre b)).1
  exact ⟨cell, (mem_common G cell.1 _).mp (chooseMove b).choose_spec.1,
    (chooseMove b).choose_spec.2⟩

end TST.PartialObservation.Belief
