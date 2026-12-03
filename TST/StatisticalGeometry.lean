module

public import TST.QuadraticGuards
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
namespace TST.StatisticalGeometry
open Matrix
open scoped Matrix RealInnerProductSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

noncomputable def energy (K : Matrix m m ℝ) (v : m → ℝ) := v ⬝ᵥ (K *ᵥ v) / 2

/-- 12.4. Covariance, effort dual et valeur du potentiel sous x ↦ Bx+b. -/
theorem affine (C B : Matrix m m ℝ) (unit : IsUnit B.det) (x μ b : m → ℝ) :
    let v := x - μ
    let w := (B *ᵥ x + b) - (B *ᵥ μ + b)
    let K := (B * C * Bᵀ)⁻¹
    K = B⁻¹ᵀ * C⁻¹ * B⁻¹ ∧ K *ᵥ w = B⁻¹ᵀ *ᵥ (C⁻¹ *ᵥ v) ∧
      energy K w = energy C⁻¹ v := by
  intro v w K
  have he : w = B *ᵥ v := by simp [w,v,mulVec_sub]
  have hk : K = B⁻¹ᵀ * C⁻¹ * B⁻¹ := by simp [K,Matrix.mul_inv_rev,transpose_nonsing_inv,Matrix.mul_assoc]
  have hg : K *ᵥ w = B⁻¹ᵀ *ᵥ (C⁻¹ *ᵥ v) := by
    rw [hk, he, mulVec_mulVec, nonsing_inv_mul_cancel_right B _ unit, ← mulVec_mulVec]
  refine ⟨hk,hg,?_⟩
  unfold energy
  rw [hg, he, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
    nonsing_inv_mul _ unit, one_mulVec]

section Guards
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- 12.13. S est la racine positive de la covariance, x = S v.
La direction v = S a réalise la borne de la garde linéaire. -/
theorem linear_guard (S : E ≃L[ℝ] E) (self : ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫) (a x : E) :
    |⟪a,x⟫| ≤ Real.sqrt (‖S.symm x‖^2 * ⟪a,S (S a)⟫) ∧
    |⟪a,S (S a)⟫| = Real.sqrt (‖S.symm (S (S a))‖^2 * ⟪a,S (S a)⟫) := by
  have cov : ⟪a,S (S a)⟫ = ‖S a‖^2 := by rw [← self,real_inner_self_eq_norm_sq]
  have shift : ⟪a,x⟫ = ⟪S a,S.symm x⟫ := by rw [self,S.apply_symm_apply]
  rw [cov,shift,S.symm_apply_apply,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    abs_of_nonneg (sq_nonneg ‖S a‖)]
  constructor
  · rw [mul_comm]; exact abs_real_inner_le_norm _ _
  · ring

theorem quadratic_guard [Nontrivial E] (S : E ≃L[ℝ] E) (self : ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫)
    (Q : E →ₗ[ℝ] E) (symm : Q.IsSymmetric) :
    ∃ l : ℝ, IsGreatest {k | Module.End.HasEigenvalue (GraphDiffusion.normalized S Q) k} l ∧
      (∀ x, ⟪x,Q x⟫ ≤ l * ‖S.symm x‖^2) ∧
      ∃ x ≠ 0, ⟪x,Q x⟫ = l * ‖S.symm x‖^2 := by
  let A := GraphDiffusion.normalized S Q
  have sa : A.IsSymmetric := fun u v => by
    change ⟪S (Q (S u)),v⟫ = ⟪u,S (Q (S v))⟫
    rw [self,symm,self]
  let i : Fin (Module.finrank ℝ E) := ⟨0,Module.finrank_pos⟩
  let _ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (sa.eigenvalues rfl) Finset.univ_nonempty
  let l := sa.eigenvalues rfl j
  have upper (k) (hk : Module.End.HasEigenvalue A k) : k ≤ l := by
    obtain ⟨p,rfl⟩ := sa.exists_eigenvalues_eq rfl hk
    exact hj p (Finset.mem_univ _)
  have inv (u v : E) : ⟪S.symm u,v⟫ = ⟪u,S.symm v⟫ := by simpa using (self (S.symm u) (S.symm v)).symm
  have bound := QuadraticGuards.physical_guard S.symm Q inv symm l upper
  let v := sa.eigenvectorBasis rfl j
  refine ⟨l,⟨sa.hasEigenvalue_eigenvalues rfl j,fun _ => upper _⟩,fun x => (bound x).1,
    S v, ?_, (bound _).2 ?_⟩
  · simpa [v] using (sa.eigenvectorBasis rfl).orthonormal.ne_zero j
  · simp [v,A,l,sa.apply_eigenvectorBasis]
end Guards

section Blocks
variable (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
local notation "P" => fromBlocks A B Bᵀ D
local notation "S" => A - B * D⁻¹ * Bᵀ

private theorem units₂₂ (pos : (P).PosDef) : IsUnit D ∧ IsUnit S := by
  have hd : D.PosDef := pos.submatrix Sum.inr_injective
  let _ := hd.isUnit.invertible
  exact ⟨hd.isUnit, by simpa [invOf_eq_nonsing_inv] using
    (isUnit_fromBlocks_iff_of_invertible₂₂.mp pos.isUnit)⟩

/-- 12.14. Élimination du bloc inférieur dans l'équation covariance × effort = écart. -/
theorem conditional_energy (pos : (P).PosDef) (x : m → ℝ) (y : n → ℝ) :
    energy P⁻¹ (Sum.elim x y) = energy D⁻¹ y + energy S⁻¹ (x - (B * D⁻¹) *ᵥ y) := by
  let z := P⁻¹ *ᵥ Sum.elim x y
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have full : P *ᵥ z = Sum.elim x y := by
    simp [z,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pos.isUnit)]
  rw [fromBlocks_mulVec] at full
  have e₁ : A *ᵥ u + B *ᵥ v = x := congrArg (· ∘ Sum.inl) full
  have e₂ : Bᵀ *ᵥ u + D *ᵥ v = y := congrArg (· ∘ Sum.inr) full
  obtain ⟨hd,hs⟩ := units₂₂ A B D pos
  have vv : D⁻¹ *ᵥ y = D⁻¹ *ᵥ (Bᵀ *ᵥ u) + v := by
    rw [← e₂,mulVec_add,mulVec_mulVec _ D⁻¹ D,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hd),one_mulVec]
  let r := x - (B * D⁻¹) *ᵥ y
  have resid : S *ᵥ u = r := by
    simp only [r, ← e₁, sub_mulVec, ← mulVec_mulVec, vv, mulVec_add]
    abel
  have uu : S⁻¹ *ᵥ r = u := by rw [← resid,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs),one_mulVec]
  have sym : D⁻¹ᵀ = D⁻¹ := by
    have d : D.PosDef := pos.submatrix Sum.inr_injective
    simpa using d.inv.isHermitian.eq
  have cross : ((B * D⁻¹) *ᵥ y) ⬝ᵥ u = y ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_mul,sym,← mulVec_mulVec,dotProduct_comm]
  change (Sum.elim x y) ⬝ᵥ z / 2 = y ⬝ᵥ (D⁻¹ *ᵥ y) / 2 + r ⬝ᵥ (S⁻¹ *ᵥ r) / 2
  rw [show z = Sum.elim u v from (Sum.elim_comp_inl_inr z).symm, sumElim_dotProduct_sumElim,uu,vv,dotProduct_add]
  simp only [r, sub_dotProduct, cross]
  ring

/-- 12.14. Minimum sur le second bloc de l'état, pour une précision P. -/
theorem marginal_energy (pos : (P).PosDef) (x : m → ℝ) :
    IsLeast (Set.range fun y : n → ℝ => energy P (Sum.elim x y)) (energy S x) ∧
    energy S x = energy (P⁻¹.toBlocks₁₁)⁻¹ x := by
  obtain ⟨hd,hs⟩ := units₂₂ A B D pos
  let _ := hd.invertible
  let _ : Invertible (A - B * ⅟D * Bᵀ) := by rw [invOf_eq_nonsing_inv]; exact hs.invertible
  let _ := pos.isUnit.invertible
  have d : D.PosDef := pos.submatrix Sum.inr_injective
  have split (y : n → ℝ) : energy P (Sum.elim x y) =
      energy D ((D⁻¹ * Bᵀ) *ᵥ x + y) + energy S x := by
    unfold energy
    simp only [dotProduct_mulVec]
    have eq := schur_complement_eq₂₂ A B x y d.isHermitian
    simpa [← add_div] using eq
  constructor
  · constructor
    · exact ⟨-((D⁻¹ * Bᵀ) *ᵥ x),by dsimp only; rw [split]; simp [energy]⟩
    · rintro _ ⟨y,rfl⟩
      dsimp only
      rw [split]
      exact le_add_of_nonneg_left (div_nonneg (by simpa using (d.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᵀ) *ᵥ x + y))) (by norm_num))
  · have eq := invOf_fromBlocks₂₂_eq A B Bᵀ D
    simp only [invOf_eq_nonsing_inv] at eq
    rw [eq]
    simp [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)]
end Blocks

end TST.StatisticalGeometry
