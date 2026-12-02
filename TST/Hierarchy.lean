module

public import TST.NetworkFlows
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace TST.Hierarchy

open Matrix Finset
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- 6.1. Chaque stock a un groupe unique. La surjectivité exclut les groupes vides. -/
structure Partition (I J : Type*) where
  group : I → J
  onto : Function.Surjective group

def Partition.matrix [DecidableEq J] (p : Partition I J) : Matrix J I ℝ :=
  fun j i => if p.group i = j then 1 else 0

def Partition.thenGroup (p : Partition I J) (q : Partition J K) : Partition I K :=
  ⟨q.group ∘ p.group, q.onto.comp p.onto⟩

/-- 6.2. Les deux termes représentent Bφ et Nr + u − d. -/
theorem quotient_balance (Q : Matrix J I ℝ) (h : ℝ → I → ℝ) (x y : I → ℝ) (t : ℝ)
    (motion : HasDerivAt h (x + y) t) :
    HasDerivAt (fun s => Q *ᵥ h s) (Q *ᵥ x + Q *ᵥ y) t := by
  classical
  let L := (Matrix.toLin' Q).toContinuousLinearMap
  rw [← mulVec_add]
  exact L.hasFDerivAt.comp_hasDerivAt t motion

omit [Fintype J] in
theorem internal_edge [DecidableEq I] [DecidableEq J] (p : Partition I J) (a b : I)
    (same : p.group a = p.group b) :
    p.matrix *ᵥ (Pi.single b 1 - Pi.single a 1) = 0 := by
  rw [mulVec_sub]
  ext j
  simp [Partition.matrix, same]

omit [Fintype I] [Fintype K] in
theorem composed_matrix [DecidableEq J] [DecidableEq K] (p : Partition I J)
    (q : Partition J K) : (p.thenGroup q).matrix = q.matrix * p.matrix := by
  ext k i
  simp [Matrix.mul_apply, Partition.matrix, Partition.thenGroup, mul_ite]
  rfl

omit [Fintype K] in
/-- 6.3. Valable pour chaque stock, registre de débit et colonne d'incidence. -/
theorem accounts [DecidableEq J] [DecidableEq K] (p : Partition I J)
    (q : Partition J K) (v : I → ℝ) :
    q.matrix *ᵥ (p.matrix *ᵥ v) = (p.thenGroup q).matrix *ᵥ v := by
  rw [composed_matrix, mulVec_mulVec]

/-- 6.9. Le maximum caractérise les contraintes séparables. -/
theorem occupancy [Nonempty I] (s c : I → ℝ) (pos : ∀ i, 0 < c i) :
    let C := ∑ i, c i
    let m := univ.sup' univ_nonempty (fun i => s i / c i)
    (∑ i, s i) / C = ∑ i, (c i / C) * (s i / c i) ∧
    (∑ i, s i) / C ≤ m ∧ (m ≤ 1 ↔ ∀ i, s i ≤ c i) := by
  intro C m
  have cp : 0 < C := sum_pos (fun i _ => pos i) univ_nonempty
  have bound (i : I) : s i ≤ m * c i :=
    (div_le_iff₀ (pos i)).mp (le_sup' (fun j => s j / c j) (mem_univ i))
  refine ⟨?_, (div_le_iff₀ cp).mpr ?_, ?_⟩
  · rw [sum_div]
    apply sum_congr rfl
    intro i _
    field_simp [cp.ne', (pos i).ne']
  · unfold C
    rw [mul_sum]
    exact sum_le_sum fun i _ => bound i
  · simp [m, sup'_le_iff, div_le_iff₀ (pos _)]

theorem hidden_boundary :
    (300 + 140 : ℝ) / (300 + 300) < 1 ∧ max (300 / 300 : ℝ) (140 / 300) = 1 := by
  norm_num

/-- Même total que dans l'exemple du manuscrit, avec dépassement strict. -/
theorem hidden_overload :
    (320 + 120 : ℝ) / (300 + 300) < 1 ∧ 1 < max (320 / 300 : ℝ) (120 / 300) := by
  norm_num

/-- C07. L'implication entre les deux garanties requiert une fibre non vide. -/
theorem safe_fibre {X : Type*} (fibre safe : Set X) (possible : fibre.Nonempty)
    (allSafe : fibre ⊆ safe) : (fibre ∩ safe).Nonempty := by
  obtain ⟨x, hx⟩ := possible
  exact ⟨x, hx, allSafe hx⟩

end TST.Hierarchy
