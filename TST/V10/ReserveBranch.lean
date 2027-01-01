module

public import TST.V10.ReserveSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveTree
open Finset
open scoped Classical


variable {J : Type*} [Fintype J] [Nonempty J] (f : J → ℝ)

def slack := univ.inf' univ_nonempty (fun j => max 0 (-f j))
def join := (∑ j, max 0 (f j)) - slack f

theorem slack_ge : 0 ≤ slack f := le_inf' _ _ fun _ _ => le_max_left _ _

theorem slack_le (i : J) : slack f ≤ max 0 (-f i) :=
  inf'_le _ (mem_univ i)

/-- The nonempty cut achieving the signed amount, including the all-surplus case. -/
theorem bestCut :
    IsGreatest {d | ∃ s : Finset J, s.Nonempty ∧ ∑ j ∈ s, f j = d} (join f) := by
  let s := univ.filter (fun j => 0 ≤ f j)
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have h := (mem_filter.mp hi).2
    have z : slack f = 0 := le_antisymm ((slack_le f i).trans
      (max_le le_rfl (neg_nonpos.mpr h))) (slack_ge f)
    unfold join
    rw [z,sub_zero]
    constructor
    · refine ⟨s,⟨i,hi⟩,?_⟩
      unfold s
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by split <;> simp <;> linarith
    rintro d ⟨t,_,rfl⟩
    exact (sum_le_sum (s := t) fun j _ => le_max_right 0 (f j)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun _ _ _ => le_max_left _ _)
  have neg (j : J) : f j < 0 := lt_of_not_ge fun h =>
    hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have z : ∑ j, max 0 (f j) = 0 := sum_eq_zero fun j _ => max_eq_left (neg j).le
  unfold join
  rw [z,zero_sub]
  constructor
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => max 0 (-f j))
    refine ⟨{i},singleton_nonempty _,?_⟩
    unfold slack
    rw [hi,sum_singleton,max_eq_right (neg_nonneg.mpr (neg i).le),neg_neg]
  rintro d ⟨t,⟨i,hi⟩,rfl⟩
  have le := slack_le f i
  rw [max_eq_right (neg_nonneg.mpr (neg i).le)] at le
  rw [← sum_erase_add _ _ hi]
  linarith [sum_nonpos (s := t.erase i) (f := f) fun j _ => (neg j).le]

theorem defer_lower (r : ℝ) (hr : 0 ≤ r) :
    r + join f ≤ ∑ j, max 0 (r + f j) := by
  obtain ⟨s,⟨i,hi⟩,eq⟩ := (bestCut f).1
  rw [← eq,← sum_erase_add _ _ hi,add_left_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun j => max 0 (r + f j))
    (subset_univ s) fun _ _ _ => le_max_left _ _)
  rw [← sum_erase_add _ _ hi]
  exact add_le_add (sum_le_sum fun j _ => le_max_of_le_right (by linarith))
    (le_max_right _ _)

/-- The same residual r is passed to every child. -/
theorem defer_plan {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ B ∧
      B-r + (∑ j, max 0 (r+f j)) ≤ C + max 0 (B-C+join f) := by
  rcases (slack_ge f).eq_or_lt with h|h
  · refine ⟨0,le_rfl,hB,?_⟩
    simp only [zero_add,sub_zero,join,← h]
    linarith [le_max_right 0 (B-C+∑ j, max 0 (f j))]
  let r := min B (slack f)
  refine ⟨r,le_min hB h.le,min_le_left _ _,?_⟩
  have z : ∑ j, max 0 (r+f j) = 0 := by
    apply sum_eq_zero
    intro j _
    have le := slack_le f j
    rcases le_max_iff.mp le with l|l
    · exact (h.not_ge l).elim
    exact max_eq_left (by linarith [show r ≤ slack f from min_le_right _ _])
  rw [z,add_zero]
  have nn : 0 ≤ ∑ j, max 0 (f j) := sum_nonneg fun _ _ => le_max_left _ _
  unfold r join
  rcases le_total B (slack f) with l|l
  · rw [min_eq_left l,sub_self]
    exact add_nonneg hC (le_max_left _ _)
  rw [min_eq_right l]
  linarith [le_max_right 0 (B-C+((∑ j, max 0 (f j))-slack f))]

end TST.V10.ReserveTree
