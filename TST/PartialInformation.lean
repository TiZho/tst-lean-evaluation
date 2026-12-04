module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TST.PartialInformation

open Set

variable {H C U : Type*}

/-- 13.7. Un candidat représente un couple modèle–état. La relation de compatibilité
tient compte des observations, des commandes passées et des incertitudes déclarées. -/
def informationSet (compatible : H → C → Prop) (history : H) : Set C :=
  {c | compatible history c}

/-- Erreur absolue maximale au sens du supremum sur les valeurs possibles. -/
noncomputable def worstError (values : Set ℝ) (a : ℝ) : ℝ :=
  sSup ((fun y => |y - a|) '' values)

private theorem worstError_eq {values : Set ℝ} (hne : values.Nonempty)
    (lo : BddBelow values) (hi : BddAbove values) (a : ℝ) :
    worstError values a = max (a - sInf values) (sSup values - a) := by
  let R := max (a - sInf values) (sSup values - a)
  have bound (y : ℝ) (hy : y ∈ values) : |y - a| ≤ R := by
    have yl := csInf_le lo hy
    have yr := le_csSup hi hy
    have left : a - sInf values ≤ R := le_max_left _ _
    have right : sSup values - a ≤ R := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have upper : R ∈ upperBounds ((fun y => |y - a|) '' values) :=
    fun _ ⟨y, hy, eq⟩ => eq ▸ bound y hy
  have err (y : ℝ) (hy : y ∈ values) : |y - a| ≤ worstError values a :=
    le_csSup ⟨R, upper⟩ (mem_image_of_mem _ hy)
  apply le_antisymm
  · exact csSup_le (hne.image _) upper
  · apply max_le
    · have h : a - worstError values a ≤ sInf values := le_csInf hne fun y hy => by
        linarith [(abs_le.mp (err y hy)).1]
      linarith
    · have h : sSup values ≤ a + worstError values a := csSup_le hne fun y hy => by
        linarith [(abs_le.mp (err y hy)).2]
      linarith

/-- 13.8. Pour un même scénario, tout estimateur a un risque au moins égal au
demi-diamètre. Le milieu atteint ce risque, même si les bornes ne sont pas réalisées. -/
theorem scalar_minimax (B : Set C) (Y : C → ℝ) (hne : B.Nonempty)
    (lo : BddBelow (Y '' B)) (hi : BddAbove (Y '' B)) :
    let l := sInf (Y '' B)
    let r := sSup (Y '' B)
    (∀ a, (r - l) / 2 ≤ worstError (Y '' B) a) ∧
      worstError (Y '' B) ((l + r) / 2) = (r - l) / 2 := by
  dsimp only
  have formula := worstError_eq (hne.image Y) lo hi
  constructor
  · intro a
    rw [formula]
    linarith [le_max_left (a - sInf (Y '' B)) (sSup (Y '' B) - a),
      le_max_right (a - sInf (Y '' B)) (sSup (Y '' B) - a)]
  · rw [formula, max_eq_left (by linarith)]
    linarith

/-- Le raffinement d'un ensemble d'information réalisé réduit le demi-diamètre au sens large. -/
theorem radius_refinement {B' B : Set C} (Y : C → ℝ) (sub : B' ⊆ B)
    (hne : B'.Nonempty) (lo : BddBelow (Y '' B)) (hi : BddAbove (Y '' B)) :
    (sSup (Y '' B') - sInf (Y '' B')) / 2 ≤ (sSup (Y '' B) - sInf (Y '' B)) / 2 := by
  have incl := image_mono (f := Y) sub
  linarith [csInf_le_csInf lo (hne.image Y) incl, csSup_le_csSup hi (hne.image Y) incl]

/-- Toutes les commandes ont la même interprétation. L'espace des successeurs
et celui des perturbations peuvent dépendre du candidat. -/
structure OneStep (C U : Type*) (X W : C → Type*) where
  allowed : C → Set U
  disturbances : (c : C) → U → Set (W c)
  next : (c : C) → U → W c → X c
  target : (c : C) → Set (X c)

variable {X W : C → Type*}

def safeActions (model : OneStep C U X W) (c : C) : Set U :=
  {u | u ∈ model.allowed c ∧
    ∀ w ∈ model.disturbances c u, model.next c u w ∈ model.target c}

def commonActions (B : Set C) (K : C → Set U) : Set U := ⋂ c ∈ B, K c

/-- 13.9. La décision dépend de l'histoire commune, et précède la perturbation. -/
theorem common_safe_iff (model : OneStep C U X W) (compatible : H → C → Prop)
    (policy : H → U) (h : H) :
    policy h ∈ commonActions (informationSet compatible h) (safeActions model) ↔
      ∀ c, compatible h c → policy h ∈ model.allowed c ∧
        ∀ w ∈ model.disturbances c (policy h), model.next c (policy h) w ∈ model.target c := by
  simp only [commonActions, mem_iInter, informationSet, mem_ofPred_eq, safeActions]

/-- Toute commande commune à l'ensemble initial reste sûre après raffinement. -/
theorem commonActions_refinement {B' B : Set C} (sub : B' ⊆ B) (K : C → Set U) :
    commonActions B K ⊆ commonActions B' K := by
  simp only [commonActions, subset_def, mem_iInter]
  intro u hu c hc
  exact hu c (sub hc)

end TST.PartialInformation
