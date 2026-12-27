module

public import TST.V10.LoopPreparation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Finset

abbrev Scenario := ℕ × ℕ
def firstStock (j : Scenario) : ℝ := (j.1 : ℝ)^2
def secondStock (j : Scenario) : ℝ := (j.2 : ℝ)^2
def Table (S : Finset Scenario) (b g : ℝ) :=
  MinimumWork S firstStock secondStock 1 1 b g

theorem table_certificate {S : Finset Scenario} {b g x : ℝ}
    (hx : x ∈ Set.Icc 0 b) (value : loss S firstStock secondStock 1 1 b x = g)
    (left : ∀ i ∈ S, g ≤ loss S firstStock secondStock 1 1 b i.1)
    (right : ∀ i ∈ S, g ≤ loss S firstStock secondStock 1 1 b (b-i.2))
    (zero : g ≤ loss S firstStock secondStock 1 1 b 0)
    (top : g ≤ loss S firstStock secondStock 1 1 b b) : Table S b g := by
  apply certify (p := firstStock) (r := secondStock) zero_lt_one zero_lt_one (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) hx value
  intro z hz _
  simp only [candidates, mem_insert, mem_union, mem_image, firstStock, secondStock,
    one_mul, Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  rcases hz with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact zero
  · exact top
  · exact left i hi
  · exact right i hi

-- Pairs encode square roots of the two stocks, in the order of note 03.
-- Every line certifies a continuous minimum, not a sampled grid.
theorem branch1 : Table {(1,4)} 6 0 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch2 : Table {(2,5)} 6 3 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch12 : Table {(1,4), (2,5)} 6 3 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch3 : Table {(4,3)} 6 5 := by
  apply table_certificate (x := 4) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch13 : Table {(1,4), (4,3)} 6 12 := by
  apply table_certificate (x := 2) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch23 : Table {(2,5), (4,3)} 6 18 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch123 : Table {(1,4), (2,5), (4,3)} 6 18 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch4 : Table {(5,4)} 6 15 := by
  apply table_certificate (x := 5) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch14 : Table {(1,4), (5,4)} 6 21 := by
  apply table_certificate (x := 2) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch24 : Table {(2,5), (5,4)} 6 27 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch124 : Table {(1,4), (2,5), (5,4)} 6 27 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch34 : Table {(4,3), (5,4)} 6 23 := by
  apply table_certificate (x := 5) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch134 : Table {(1,4), (4,3), (5,4)} 6 33 := by
  apply table_certificate (x := 2) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem branch234 : Table {(2,5), (4,3), (5,4)} 6 42 := by
  apply table_certificate (x := 1) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem original12 : Table {(6,4), (6,3)} 9 7 := by
  apply table_certificate (x := 6) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem original34 : Table {(4,6), (3,6)} 9 7 := by
  apply table_certificate (x := 3) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem original13 : Table {(6,4), (4,6)} 9 31 := by
  apply table_certificate (x := 4) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem original24 : Table {(6,3), (3,6)} 9 27 := by
  apply table_certificate (x := 3) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

theorem original1234 : Table {(6,4), (6,3), (4,6), (3,6)} 9 61 := by
  apply table_certificate (x := 3) <;>
    norm_num [Set.mem_Icc, forall_mem_insert, loss, sum_insert, deficit, firstStock, secondStock, max_def]

end TST.V10.TwoSites
