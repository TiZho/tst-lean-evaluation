module

public import TST.V10.Certificates
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

variable {W P Y Z : Type*}

/-- B y is the set of worlds compatible with the observed history y.
Histories may overlap, and an impossible history gives no constraint. -/
def Wins (B : Y → Finset W) (ok : W → P → Prop) :=
  ∃ π : Y → P, ∀ y w, w ∈ B y → ok w (π y)

def restrict (B : Y → Finset W) (d : W → ℝ) (k : ℝ) (y : Y) :=
  (B y).filter (fun w => d w ≤ k)

variable {B : Y → Finset W} {ok : W → P → Prop}

theorem common_iff :
    Wins B ok ↔ ∀ y, ∃ p, ∀ w ∈ B y, ok w p := by
  constructor
  · rintro ⟨π,h⟩ y
    exact ⟨π y,h y⟩
  · intro h
    choose π hπ using h
    exact ⟨π,hπ⟩

theorem possible_iff [Nonempty P] :
    Wins B ok ↔ ∀ y, (B y).Nonempty → ∃ p, ∀ w ∈ B y, ok w p := by
  rw [common_iff]
  constructor
  · exact fun h y _ => h y
  · intro h y
    by_cases ne : (B y).Nonempty
    · exact h y ne
    · exact ⟨Classical.arbitrary P,fun w hw => (ne ⟨w,hw⟩).elim⟩

theorem operational {live : W → P → Prop} (sound : ∀ w p, ok w p → live w p)
    (win : Wins B ok) {w : W} (visible : ∃ y, w ∈ B y) :
    ∃ p, ok w p ∧ live w p := by
  obtain ⟨π,h⟩ := win
  obtain ⟨y,hy⟩ := visible
  exact ⟨π y,h y w hy,sound _ _ (h y w hy)⟩

theorem refine_policy [Nonempty P] {B' : Z → Finset W} {ok' : W → P → Prop}
    (refines : ∀ z, (B' z).Nonempty → ∃ y, B' z ⊆ B y)
    (keep : ∀ w p, ok w p → ok' w p) (win : Wins B ok) :
    Wins B' ok' := by
  apply possible_iff.mpr
  intro z hz
  obtain ⟨y,hy⟩ := refines z hz
  obtain ⟨p,hp⟩ := common_iff.mp win y
  exact ⟨p,fun w hw => keep w p (hp w (hy hw))⟩

theorem full_info {s : Finset W} :
    Wins (fun w : s => ({w.val} : Finset W)) ok ↔ ∀ w ∈ s, ∃ p, ok w p := by
  rw [common_iff]
  simp [Subtype.forall]

/-- Every pair admits a decision, yet all three worlds together do not. -/
theorem triangle :
    (∀ i j : Fin 3, ∃ p : Fin 3, p ≠ i ∧ p ≠ j) ∧
    ¬ Wins (fun _ : Unit => (univ : Finset (Fin 3))) (fun w p => p ≠ w) := by
  constructor
  · decide
  · rintro ⟨π,h⟩
    exact h () (π ()) (mem_univ _) rfl

end TST.V10.Trust
