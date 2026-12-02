module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TST.Relaxation

open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

noncomputable def energy (K : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  (star x ⬝ᵥ (K *ᵥ x)) / 2

/-- 6.8. Complétion du carré, positivité de la raideur effective et minimum unique. -/
theorem schur (A : Matrix I I ℝ) (B : Matrix I J ℝ) (D : Matrix J J ℝ)
    (pos : (fromBlocks A B Bᴴ D).PosDef) :
    let R := A - B * D⁻¹ * Bᴴ
    R.PosDef ∧ ∀ x : I → ℝ,
      let p := -((D⁻¹ * Bᴴ) *ᵥ x)
      ∀ y : J → ℝ,
        let H := energy (fromBlocks A B Bᴴ D) (Sum.elim x y)
        H = energy R x + energy D (y - p) ∧ energy R x ≤ H ∧
          (H = energy R x ↔ y = p) := by
  classical
  intro R
  have pd : D.PosDef := pos.submatrix (Sum.inr_injective (α := I))
  let _ := pd.isUnit.invertible
  let p := fun x => -((D⁻¹ * Bᴴ) *ᵥ x)
  have square (x : I → ℝ) (y : J → ℝ) :
      energy (fromBlocks A B Bᴴ D) (Sum.elim x y) =
        energy R x + energy D (y - p x) := by
    have h := schur_complement_eq₂₂ A B x y pd.1
    simp only [← dotProduct_mulVec] at h
    unfold energy R p
    rw [sub_neg_eq_add, add_comm y, h, add_div, add_comm]
  have zero : energy D 0 = 0 := by simp [energy]
  constructor
  · apply PosDef.of_dotProduct_mulVec_pos ((IsHermitian.fromBlocks₂₂ A B pd.1).mp pos.1)
    intro x hx
    have nz : Sum.elim x (p x) ≠ 0 := by
      intro h
      exact hx (funext fun i => congrFun h (Sum.inl i))
    have h := square x (p x)
    rw [sub_self, zero, add_zero] at h
    have strict := pos.dotProduct_mulVec_pos nz
    unfold energy R at h
    linarith
  · intro x z y H
    have h : H = energy R x + energy D (y - z) := square x y
    refine ⟨h, ?_⟩
    by_cases eq : y = z
    · simp [h, eq, zero]
    · have strict : 0 < energy D (y - z) :=
        div_pos (pd.dotProduct_mulVec_pos (sub_ne_zero.mpr eq)) (by norm_num)
      exact ⟨by linarith, iff_of_false (by linarith) eq⟩

end TST.Relaxation
