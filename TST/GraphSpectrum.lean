module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Order.Extension.Linear
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace TST.GraphSpectrum

open Finset Matrix Relation
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

def Reach {R : Type*} [Zero R] (M : Matrix V V R) :=
  ReflTransGen (fun j i => M i j ≠ 0)

/-- Les sommets d'une CFC ont exactement les mêmes descendants. -/
noncomputable def component {R : Type*} [Zero R] (M : Matrix V V R) (i : V) :
    LinearExtension (Set V) := toLinearExtension {j | Reach M i j}

omit [Fintype V] [DecidableEq V] in
theorem component_eq {R : Type*} [Zero R] (M : Matrix V V R) (i j : V) :
    component M i = component M j ↔ Reach M i j ∧ Reach M j i := by
  change {v | Reach M i v} = {v | Reach M j v} ↔ _
  constructor
  · intro h
    exact ⟨(Set.ext_iff.mp h j).mpr .refl, (Set.ext_iff.mp h i).mp .refl⟩
  · rintro ⟨ij, ji⟩
    exact Set.Subset.antisymm (fun _ h => ji.trans h) (fun _ h => ij.trans h)

omit [Fintype V] [DecidableEq V] in
theorem triangular {R : Type*} [Zero R] (M : Matrix V V R) : M.BlockTriangular (component M) := by
  intro i j h
  by_contra edge
  apply h.not_ge
  apply toLinearExtension.monotone
  exact fun k hk => ReflTransGen.head edge hk

/-- 5.1. Le supremum est un maximum sur les blocs occupés du graphe fini. -/
theorem component_radius (M : Matrix V V ℂ) :
    spectralRadius ℂ M = ⨆ i : V, spectralRadius ℂ (M.toSquareBlock (component M) (component M i)) := by
  classical
  have spec (z : ℂ) : z ∈ spectrum ℂ M ↔
      ∃ i : V, z ∈ spectrum ℂ (M.toSquareBlock (component M) (component M i)) := by
    simp only [mem_spectrum_iff_isRoot_charpoly, (triangular M).charpoly, Polynomial.isRoot_prod,
      mem_image, mem_univ, true_and, exists_exists_eq_and]
  simp_rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    obtain ⟨i, hi⟩ := (spec z).mp hz
    exact le_iSup_of_le i (le_iSup₂_of_le z hi le_rfl)
  · exact iSup_le fun i => iSup₂_le fun z hz => le_iSup₂_of_le z ((spec z).mpr ⟨i, hz⟩) le_rfl

/-- Ordre composante par composante pour les gains réels. -/
def Nonnegative (M : Matrix V V ℝ) : Prop := ∀ i j, 0 ≤ M i j

theorem pow_nonnegative {M : Matrix V V ℝ} (h : Nonnegative M) (n : ℕ) : Nonnegative (M ^ n) := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (h k j)

omit [DecidableEq V] in
theorem gain_mono {M : Matrix V V ℝ} (h : Nonnegative M) :
    Monotone M.mulVec := fun _ _ hv i =>
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (h i j)

/-- 4.4. Un cycle interdit comprend aussi une boucle de longueur un. -/
theorem dag_nilpotent (M : Matrix V V ℝ)
    (acyclic : ∀ i j, M i j ≠ 0 → ¬ Reach M i j) : M ^ Fintype.card V = 0 := by
  classical
  let desc (i : V) := univ.filter (Reach M i)
  have drops (i j : V) (edge : M i j ≠ 0) : (desc i).card < (desc j).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro k hk
      simp only [desc, mem_filter, mem_univ, true_and] at hk ⊢
      exact ReflTransGen.head edge hk
    · intro eq
      have self : j ∈ desc j := mem_filter.mpr ⟨mem_univ _, .refl⟩
      exact acyclic i j edge (mem_filter.mp (eq ▸ self : j ∈ desc i)).2
  have vanish (n : ℕ) (i j : V) (short : (desc j).card < (desc i).card + n) :
      (M ^ n) i j = 0 := by
    induction n generalizing i j with
    | zero =>
      have ne : i ≠ j := by rintro rfl; omega
      simp [ne]
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply sum_eq_zero
      intro k _
      by_cases edge : M k j = 0
      · simp [edge]
      · have d := drops k j edge
        rw [ih i k (by omega), zero_mul]
  ext i j
  have pos := card_pos.mpr (show (desc i).Nonempty from ⟨i, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩)
  have bound := card_le_univ (desc j)
  exact vanish _ i j (by omega)

theorem dag_propagation (M : Matrix V V ℝ) (positive : Nonnegative M)
    (acyclic : ∀ i j, M i j ≠ 0 → ¬ Reach M i j) (v b : V → ℝ)
    (load : v ≤ M *ᵥ v + b) : v ≤ ∑ k ∈ range (Fintype.card V), (M ^ k) *ᵥ b := by
  have iter (n : ℕ) : v ≤ (M ^ n) *ᵥ v + ∑ k ∈ range n, (M ^ k) *ᵥ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := gain_mono (pow_nonnegative positive n) load
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ] at step
      rw [sum_range_succ]
      intro i
      have h := ih i
      have g := step i
      simp only [Pi.add_apply] at h g ⊢
      linarith
  simpa [dag_nilpotent M acyclic] using iter (Fintype.card V)

end TST.GraphSpectrum
