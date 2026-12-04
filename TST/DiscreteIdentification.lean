module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section
noncomputable section
namespace TST.DiscreteIdentification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {p n q : Type*} [Fintype p] [Fintype n]

/-- Empile les états et les entrées de chacun des N pas observés. -/
theorem snapshot_equation [Fintype q] {N : ℕ} (A : Matrix q q ℝ) (B : Matrix q p ℝ)
    (x : Fin (N + 1) → q → ℝ) (u : Fin N → p → ℝ) (e : Fin N → q → ℝ)
    (step : ∀ k, x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k + e k) :
    Matrix.of (fun i (k : Fin N) => x k.succ i) =
      fromCols A B * fromRows (Matrix.of fun i k => x k.castSucc i) (Matrix.of fun i k => u k i) +
        Matrix.of (fun i k => e k i) := by
  rw [fromCols_mul_fromRows]
  ext i k
  exact congrFun (step k) i

variable [DecidableEq p]

/-- Pseudo-inverse à droite dans le cas du plein rang en lignes. -/
def rightInverse (Z : Matrix p n ℝ) : Matrix n p ℝ := Zᵀ * (Z * Zᵀ)⁻¹

def estimate (Y : Matrix q n ℝ) (Z : Matrix p n ℝ) := Y * rightInverse Z

/-- Racine de la plus petite valeur propre du grammien des lignes. -/
def sigmaMin (Z : Matrix p n ℝ) := Real.sqrt (sInf (spectrum ℝ (Z * Zᵀ)))

omit [DecidableEq p] in
private theorem gram_pos {Z : Matrix p n ℝ} (full : Z.rank = Fintype.card p) :
    (Z * Zᵀ).PosDef := by
  have ind : LinearIndependent ℝ Z.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Z.rank_eq_finrank_span_row]
    exact full.symm
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self Z (vecMul_injective_iff.mpr ind)

theorem mul_rightInverse {Z : Matrix p n ℝ} (full : Z.rank = Fintype.card p) :
    Z * rightInverse Z = 1 := by
  rw [rightInverse, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (gram_pos full).isUnit)]

theorem estimate_error {Y E : Matrix q n ℝ} {Θ : Matrix q p ℝ} {Z : Matrix p n ℝ}
    (data : Y = Θ * Z + E) (full : Z.rank = Fintype.card p) :
    estimate Y Z - Θ = E * rightInverse Z := by
  simp [estimate, data, Matrix.add_mul, Matrix.mul_assoc, mul_rightInverse full]

private theorem inverse_norm_at_min {G : Matrix p p ℝ} (pos : G.PosDef) (j : p)
    (least : ∀ i, pos.1.eigenvalues j ≤ pos.1.eigenvalues i) :
    ‖G⁻¹‖ = (pos.1.eigenvalues j)⁻¹ := by
  let d := pos.1.eigenvalues
  let U := pos.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix p p ℝ) U
  have hd (i : p) : 0 < d i := pos.eigenvalues_pos i
  have diag : G = φ (diagonal d) := pos.1.spectral_theorem
  have prod : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := p) (α := ℝ) using 1
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i).ne'
  have invdiag : G⁻¹ = φ (diagonal fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = φ (diagonal d) * φ (diagonal fun i => (d i)⁻¹) := congrArg (· * _) diag
      _ = 1 := by rw [← map_mul, prod, map_one]
  rw [invdiag]
  simp only [φ, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  change ‖fun i => (d i)⁻¹‖ = (d j)⁻¹
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (hd j).le)).mpr
    intro i
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i))] using
      (inv_anti₀ (hd j) (least i))
  · simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd j))] using
      norm_le_pi_norm (fun i => (d i)⁻¹) j

/-- Le conditionnement est déterminé par le spectre du grammien. -/
theorem rightInverse_norm [Nonempty p] {Z : Matrix p n ℝ}
    (full : Z.rank = Fintype.card p) :
    0 < sigmaMin Z ∧ ‖rightInverse Z‖ = (sigmaMin Z)⁻¹ := by
  classical
  let G := Z * Zᵀ
  have pos : G.PosDef := gram_pos full
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ pos.1.eigenvalues
    Finset.univ_nonempty
  have least (i : p) := hj i (Finset.mem_univ i)
  have hl : IsLeast (spectrum ℝ G) (pos.1.eigenvalues j) := by
    rw [pos.1.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨j, rfl⟩, fun _ ⟨i, hi⟩ => hi ▸ least i⟩
  have hs : sigmaMin Z = Real.sqrt (pos.1.eigenvalues j) := congrArg Real.sqrt hl.csInf_eq
  have symm : G⁻¹ᵀ = G⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pos.inv.1.eq
  have gram : (rightInverse Z)ᴴ * rightInverse Z = G⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, rightInverse, transpose_mul, transpose_transpose]
    change (G⁻¹ᵀ * Z) * (Zᵀ * G⁻¹) = G⁻¹
    rw [symm, ← Matrix.mul_assoc, Matrix.mul_assoc G⁻¹ Z Zᵀ,
      nonsing_inv_mul G ((isUnit_iff_isUnit_det G).mp pos.isUnit), one_mul]
  rw [hs]
  refine ⟨Real.sqrt_pos.mpr (pos.eigenvalues_pos j), ?_⟩
  rw [← Real.sqrt_inv, ← inverse_norm_at_min pos j least, ← gram,
    l2_opNorm_conjTranspose_mul_self, Real.sqrt_mul_self (norm_nonneg _)]

theorem stability [Fintype q] [DecidableEq n] [Nonempty p] {Y E : Matrix q n ℝ} {Θ : Matrix q p ℝ}
    {Z : Matrix p n ℝ} (data : Y = Θ * Z + E) (full : Z.rank = Fintype.card p) :
    ‖estimate Y Z - Θ‖ ≤ ‖E‖ / sigmaMin Z := by
  rw [estimate_error data full, div_eq_mul_inv, ← (rightInverse_norm full).2]
  exact l2_opNorm_mul _ _

theorem exact_recovery {Θ : Matrix q p ℝ} {Z : Matrix p n ℝ}
    (full : Z.rank = Fintype.card p) :
    estimate (Θ * Z) Z = Θ ∧ ∀ Ψ : Matrix q p ℝ, Ψ * Z = Θ * Z ↔ Ψ = Θ := by
  have recover (M : Matrix q p ℝ) : estimate (M * Z) Z = M := by
    simp [estimate, Matrix.mul_assoc, mul_rightInverse full]
  refine ⟨recover Θ, fun Ψ => ⟨?_, fun h => h ▸ rfl⟩⟩
  intro h
  exact (recover Ψ).symm.trans ((congrArg (fun Y => estimate Y Z) h).trans (recover Θ))

omit [DecidableEq p] in
/-- Toute solution exacte admet un concurrent lorsque le rang en lignes est déficient. -/
theorem ambiguity [Nonempty q] (Θ : Matrix q p ℝ) {Z : Matrix p n ℝ}
    (deficient : Z.rank < Fintype.card p) :
    ∃ Ψ ≠ Θ, Ψ * Z = Θ * Z := by
  classical
  have h : ¬ Function.Injective Z.vecMul := fun hinj =>
    deficient.ne (vecMul_injective_iff.mp hinj).rank_matrix
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨v, w, same, diff⟩ := h
  let D : Matrix q p ℝ := fun _ j => v j - w j
  have null : D * Z = 0 := by
    ext i k
    exact congrFun (show (v - w) ᵥ* Z = 0 by rw [sub_vecMul, same, sub_self]) k
  refine ⟨Θ + D, ?_, by rw [Matrix.add_mul, null, add_zero]⟩
  intro eq
  apply diff
  funext j
  have entry := congrArg (fun M : Matrix q p ℝ => M (Classical.arbitrary q) j) eq
  change _ + (v j - w j) = _ at entry
  linarith

end TST.DiscreteIdentification
