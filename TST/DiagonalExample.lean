module

public import TST.LayerApproximation
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Architecture.Diagonal
open Approximation Finset Module
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
def entries : Fin 3 → ℝ := ![256, 4, 1/10]

/-- §30.4. The full target, in fixed Euclidean coordinates. -/
def target : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i => entries i * x i
    map_add' := by intro x y; ext i; simp [mul_add]
    map_smul' := by intro a x; ext i; simp [mul_left_comm]
  }

theorem target_apply (x : Space) (i : Fin 3) : target x i = entries i * x i := rfl

theorem on_axis (i : Fin 3) :
    target (EuclideanSpace.single i 1) = entries i • EuclideanSpace.single i 1 := by
  ext j
  rw [target_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- Each squared diagonal entry is an eigenvalue of M* M. -/
theorem gram_eigenvalue (i : Fin 3) :
    End.HasEigenvalue (target.toLinearMap.adjoint.comp target.toLinearMap) (entries i ^ 2) := by
  apply End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single i 1)
  constructor
  · rw [End.mem_eigenspace_iff]
    apply ext_inner_right ℝ
    intro x
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    change ⟪target (EuclideanSpace.single i 1), target x⟫ = _
    rw [on_axis, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, target_apply]
    ring
  · intro h
    have := congrArg (fun x : Space => x i) h
    simp at this

theorem singular_entry (i : Fin 3) : ∃ j : Fin 3, σ target j = entries i := by
  have dim : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  obtain ⟨j, eq⟩ :=
    target.toLinearMap.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq dim (gram_eigenvalue i)
  have nn : 0 ≤ entries i := by fin_cases i <;> norm_num [entries]
  refine ⟨j, (sq_eq_sq₀ (sigma_nonneg target j) nn).mp ?_⟩
  rw [σ, target.toLinearMap.sq_singularValues_fin dim]
  simpa using eq

theorem spectrum :
    σ target 0 = 256 ∧ σ target 1 = 4 ∧ σ target 2 = 1/10 := by
  obtain ⟨i, hi⟩ := singular_entry 0
  obtain ⟨j, hj⟩ := singular_entry 1
  obtain ⟨k, hk⟩ := singular_entry 2
  norm_num [entries] at hi hj hk
  have ij : i.val < j.val := by
    by_contra! h
    have contra := sigma_anti target h
    rw [hi, hj] at contra
    norm_num at contra
  have jk : j.val < k.val := by
    by_contra! h
    have contra := sigma_anti target h
    rw [hj, hk] at contra
    norm_num at contra
  rw [show i.val = 0 by omega] at hi
  rw [show j.val = 1 by omega] at hj
  rw [show k.val = 2 by omega] at hk
  exact ⟨hi, hj, hk⟩

theorem target_rank : rank target = 3 := by
  have high : rank target ≤ 3 := target.toLinearMap.finrank_range_le.trans_eq
    finrank_euclideanSpace_fin
  have low : 2 < rank target := by
    apply target.toLinearMap.singularValues_pos_iff_lt_finrank_range.mp
    change 0 < σ target 2
    rw [spectrum.2.2]
    norm_num
  exact le_antisymm high low

theorem target_norm : ‖target‖ = 256 := (norm_eq_sigma target).trans spectrum.1

/-- The two numerical tests of 29.3 for any bottleneck width and depth. -/
theorem thresholds (w L : ℕ) :
    (rank target ≤ w ∧ ‖target‖ ≤ ∏ _i ∈ range L, (2 : ℝ)) ↔ 3 ≤ w ∧ 8 ≤ L := by
  rw [target_rank, target_norm, prod_const, card_range]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_contra! small
    have le := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show L ≤ 7 by omega)
    exact (by norm_num : ¬ (256 : ℝ) ≤ 2 ^ 7) (h.trans le)
  · intro h
    exact (show (256 : ℝ) ≤ 2 ^ 8 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) h)

/-- Three input and output coordinates, w coordinates at each internal cut. -/
abbrev Layers (w L i : ℕ) := EuclideanSpace ℝ (Fin (if i = 0 ∨ i = L then 3 else w))

theorem narrowest {w L : ℕ} (hw : w ≤ 3) (hl : 2 ≤ L) : width (Layers w L) L = w := by
  unfold width
  apply le_antisymm
  · apply (inf'_le _ (show 1 ∈ range (L+1) by simp; omega)).trans
    rw [finrank_euclideanSpace_fin]
    simp [show 1 ≠ L by omega]
  · apply le_inf'
    intro i _
    rw [finrank_euclideanSpace_fin]
    split <;> first | exact hw | exact le_rfl

theorem exact_at_threshold :
    Realizes (E := Layers 3 8) (L := 8) target (fun _ => 2) := by
  rw [realization_iff (by decide) _ (by intros; norm_num)]
  change rank target ≤ width (Layers 3 8) 8 ∧ ‖target‖ ≤ ∏ _i ∈ range 8, (2 : ℝ)
  rw [narrowest (by decide) (by decide), thresholds]
  decide

theorem width_two_depth_eight :
    IsLeast (errors (E := Layers 2 8) (L := 8) target (fun _ => 2)) (1/10) := by
  have h := minimum_error (E := Layers 2 8) (L := 8) (g := fun _ => 2)
    target (by decide) (by intros; norm_num)
  rw [narrowest (by decide) (by decide), prod_const, card_range] at h
  change IsLeast _ (error target 2 (2 ^ 8)) at h
  norm_num [error, spectrum.1, spectrum.2.2] at h ⊢
  exact h

theorem width_two_depth_seven :
    IsLeast (errors (E := Layers 2 7) (L := 7) target (fun _ => 2)) 128 := by
  have h := minimum_error (E := Layers 2 7) (L := 7) (g := fun _ => 2)
    target (by decide) (by intros; norm_num)
  rw [narrowest (by decide) (by decide), prod_const, card_range] at h
  change IsLeast _ (error target 2 (2 ^ 7)) at h
  norm_num [error, spectrum.1, spectrum.2.2] at h
  exact h

theorem width_one_depth_eight :
    IsLeast (errors (E := Layers 1 8) (L := 8) target (fun _ => 2)) 4 := by
  have h := minimum_error (E := Layers 1 8) (L := 8) (g := fun _ => 2)
    target (by decide) (by intros; norm_num)
  rw [narrowest (by decide) (by decide), prod_const, card_range] at h
  change IsLeast _ (error target 1 (2 ^ 8)) at h
  norm_num [error, spectrum.1, spectrum.2.1] at h
  exact h

end TST.Architecture.Diagonal
