module

public import TST.V10.Restoration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

open Frontier
variable {E A : Type*} [Fintype E] (policies : Finset A) (req : A → Finset E)

def succeeds (D : Finset E) := ∃ π ∈ policies, req π ⊆ D

def failures := univ.filter fun D => ¬ succeeds policies req D

def maximalFailures := (failures policies req).filter
  (fun M => Maximal (· ∈ failures policies req) M)

theorem avoids_failure (D : Finset E) :
    succeeds policies req D ↔
      ∀ M ∈ maximalFailures policies req, ∃ i ∈ D, i ∉ M := by
  constructor
  · rintro ⟨π,hπ,sub⟩ M hM
    apply not_subset.mp
    intro h
    exact (mem_filter.mp (mem_filter.mp hM).1).2 ⟨π,hπ,sub.trans h⟩
  · intro test
    by_contra h
    have mem : D ∈ failures policies req := mem_filter.mpr ⟨mem_univ _,h⟩
    let T := (failures policies req).filter (D ⊆ ·)
    obtain ⟨M,hM,largest⟩ := T.exists_max_image card ⟨D,mem_filter.mpr ⟨mem,Subset.rfl⟩⟩
    obtain ⟨bad,sub⟩ := mem_filter.mp hM
    have m : Maximal (· ∈ failures policies req) M := by
      refine ⟨bad,?_⟩
      intro N hn hsub
      exact (eq_of_subset_of_card_le hsub (largest N
        (mem_filter.mpr ⟨hn,sub.trans hsub⟩))).ge
    obtain ⟨i,hi,out⟩ := test M (mem_filter.mpr ⟨m.1,m⟩)
    exact out (sub hi)

def purchases := univ.filter fun D : Finset E =>
  ∀ M ∈ maximalFailures policies req, ∃ i ∈ D, i ∉ M

theorem purchase_iff (D : Finset E) :
    D ∈ purchases policies req ↔ succeeds policies req D := by
  rw [avoids_failure,purchases,mem_filter,and_iff_right (mem_univ _)]

theorem restoration (a : E → ℝ) (ha : ∀ i, 0 ≤ a i) :
    price policies (fun π => mass a (req π)) = price (purchases policies req) (mass a) := by
  apply ext_budget
  intro b
  rw [price_le,price_le]
  constructor
  · rintro ⟨π,hπ,h⟩
    exact ⟨req π,(purchase_iff policies req _).mpr ⟨π,hπ,Subset.rfl⟩,h⟩
  · rintro ⟨D,hD,h⟩
    obtain ⟨π,hπ,sub⟩ := (purchase_iff policies req _).mp hD
    exact ⟨π,hπ,(mass_mono a ha sub).trans h⟩

theorem finite_iff (a : E → ℝ) :
    price (purchases policies req) (mass a) ≠ ⊤ ↔ succeeds policies req univ := by
  rw [ne_eq,price_top,← ne_eq,← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨π,hπ,_⟩ := (purchase_iff policies req _).mp hD
    exact ⟨π,hπ,subset_univ _⟩
  · exact fun h => ⟨univ,(purchase_iff policies req _).mpr h⟩

section
variable [DecidableEq E]

def score (g : Finset E → Prop) (D : Finset E) : ℤ := if g D then 1 else 0
def interaction (g : Finset E → Prop) (D : Finset E) (i j : E) :=
  score g (insert i (insert j D)) - score g (insert i D) - score g (insert j D) + score g D

omit [Fintype E] in
theorem interaction_iff (g : Finset E → Prop) (mono : Monotone g)
    (D : Finset E) (i j : E) :
    (interaction g D i j = 1 ↔ ¬g D ∧ ¬g (insert i D) ∧ ¬g (insert j D) ∧
      g (insert i (insert j D))) ∧
    (interaction g D i j = -1 ↔ ¬g D ∧ g (insert i D) ∧ g (insert j D)) ∧
    interaction g D i j ∈ ({-1,0,1} : Finset ℤ) := by
  have a : g D → g (insert i D) := mono (subset_insert _ _)
  have b : g D → g (insert j D) := mono (subset_insert _ _)
  have u : g (insert i D) → g (insert i (insert j D)) :=
    mono (insert_subset_insert i (subset_insert _ _))
  have v : g (insert j D) → g (insert i (insert j D)) := mono (subset_insert _ _)
  unfold interaction score
  split_ifs <;> simp_all
end

end TST.V10.Trust
