module

public import TST.V10.Timing
public import TST.V10.SignalTable
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Timing

def required (S : Finset Scenario) (b : ℝ) :=
  sInf {g | ∃ a ∈ Set.Icc 0 b, ∃ e ∈ Set.Icc 0 b, raw S firstStock secondStock 1 1 b a e = g}

theorem Table.value {S : Finset Scenario} {b g : ℝ} (cert : Table S b g) : required S b = g :=
  IsLeast.csInf_eq cert

/-- Order of the rows on page 11, with the answer containing scenario 1 first. -/
def branches : Fin 7 → Finset Scenario × Finset Scenario :=
  ![({(1,4)}, {(2,5), (4,3), (5,4)}),
    ({(1,4), (2,5)}, {(4,3), (5,4)}),
    ({(1,4), (4,3)}, {(2,5), (5,4)}),
    ({(1,4), (2,5), (4,3)}, {(5,4)}),
    ({(1,4), (5,4)}, {(2,5), (4,3)}),
    ({(1,4), (2,5), (5,4)}, {(4,3)}),
    ({(1,4), (4,3), (5,4)}, {(2,5)})]

/-- Every nontrivial split occurs, up to swapping the two answers. -/
theorem exhaustive :
    let U : Finset Scenario := {(1,4),(2,5),(4,3),(5,4)}
    ∀ S ∈ U.powerset, S ≠ ∅ → S ≠ U →
      ∃ i : Fin 7, branches i = (S, U \ S) ∨ branches i = (U \ S, S) := by
  decide +kernel

def score (t : ℝ) (i : Fin 7) :=
  rate 10 t (required (branches i).1 6) (required (branches i).2 6)

theorem score_eq (t : ℝ) (i : Fin 7) :
    score t i = rate 10 t (![0,3,12,18,21,27,33] i) (![42,23,27,15,18,5,3] i) := by
  fin_cases i
  · exact congrArg₂ (rate 10 t) (Table.value branch1) (Table.value branch234)
  · exact congrArg₂ (rate 10 t) (Table.value branch12) (Table.value branch34)
  · exact congrArg₂ (rate 10 t) (Table.value branch13) (Table.value branch24)
  · exact congrArg₂ (rate 10 t) (Table.value branch123) (Table.value branch4)
  · exact congrArg₂ (rate 10 t) (Table.value branch14) (Table.value branch23)
  · exact congrArg₂ (rate 10 t) (Table.value branch124) (Table.value branch3)
  · exact congrArg₂ (rate 10 t) (Table.value branch134) (Table.value branch2)

variable {t : ℝ}

theorem switch (ht : t ∈ Set.Icc (0 : ℝ) 10) :
    (score t 3 < score t 1 ↔ t < 130/23) ∧ (score t 1 < score t 3 ↔ 130/23 < t) := by
  have cmp := switch_iff (a:=18) (c:=15) (d:=3) (e:=23) (by norm_num) ht
    (by norm_num [max_def]) (by norm_num)
  rw [score_eq, score_eq]
  change (rate 10 t 18 15 < rate 10 t 3 23 ↔ _) ∧ (rate 10 t 3 23 < rate 10 t 18 15 ↔ _)
  rw [cmp.1, cmp.2]
  norm_num [max_def]
  constructor <;> constructor <;> intro h <;> linarith

private theorem strict_both (ht : t ∈ Set.Icc (0 : ℝ) 10) {a c d e : ℝ}
    (worst : max a c < max d e) (total : a+c < d+e) :
    rate 10 t a c < rate 10 t d e := by
  unfold rate
  exact max_lt_iff.mpr ⟨(div_lt_div_of_pos_right worst (by norm_num : (0 : ℝ) < 10)).trans_le
    (le_max_left _ _), (div_lt_div_of_pos_right total (show 0 < 2*10-t by linarith [ht.2])).trans_le
    (le_max_right _ _)⟩

theorem dominated (ht : t ∈ Set.Icc (0 : ℝ) 10) (i : Fin 7) :
    i = 3 ∨ i = 1 ∨ score t 3 < score t i ∨ score t 1 < score t i := by
  fin_cases i
  · right; right; right
    rw [score_eq, score_eq]
    apply strict_both ht <;> norm_num [max_def]
  · exact Or.inr (Or.inl rfl)
  · right; right; right
    rw [score_eq, score_eq]
    apply strict_both ht <;> norm_num [max_def]
  · exact Or.inl rfl
  · right; right; left
    rw [score_eq, score_eq]
    apply strict_both ht <;> norm_num [max_def]
  · right; right; right
    rw [score_eq, score_eq]
    apply strict_both ht <;> norm_num [max_def]
  · right; right; right
    rw [score_eq, score_eq]
    apply strict_both ht <;> norm_num [max_def]

/-- All minimizers, including both answers exactly at the crossover. -/
theorem optimal_iff (ht : t ∈ Set.Icc (0 : ℝ) 10) (i : Fin 7) :
    (∀ j, score t i ≤ score t j) ↔
      (i = 3 ∧ t ≤ 130/23) ∨ (i = 1 ∧ 130/23 ≤ t) := by
  obtain ⟨early,late⟩ := switch ht
  constructor
  · intro best
    rcases dominated ht i with rfl | rfl | h | h
    · exact Or.inl ⟨rfl, le_of_not_gt (fun h => (late.mpr h).not_ge (best 1))⟩
    · exact Or.inr ⟨rfl, le_of_not_gt (fun h => (early.mpr h).not_ge (best 3))⟩
    · exact (h.not_ge (best 3)).elim
    · exact (h.not_ge (best 1)).elim
  · intro win j
    have both : score t i ≤ score t 3 ∧ score t i ≤ score t 1 := by
      rcases win with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact ⟨le_rfl, le_of_not_gt (fun e => h.not_gt (late.mp e))⟩
      · exact ⟨le_of_not_gt (fun e => h.not_gt (early.mp e)), le_rfl⟩
    rcases dominated ht j with rfl | rfl | h | h
    · exact both.1
    · exact both.2
    · exact both.1.trans h.le
    · exact both.2.trans h.le

end TST.V10.TwoSites
