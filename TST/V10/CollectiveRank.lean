module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Schedule
open Finset
open scoped Classical

variable {E : Type*} [Fintype E] {m n : ℕ}

def Fits (m n : ℕ) (r : E → ℕ) := (∀ i, r i ≤ n) ∧ ∑ i, r i ≤ m*n

def slow (r : E → ℕ) (s : Finset E) (i : E) :=
  if i ∈ s then r i - 1 else r i

/-- All feasible activations and their admissible environmental outcomes. -/
structure Work (E : Type*) where
  next : (E → ℕ) → Finset E → (E → ℕ) → Prop
  progress : ∀ r s t, next r s t → t ≤ slow r s
  attainable : ∀ r s, next r s (slow r s)

def Finish (w : Work E) (m : ℕ) : ℕ → (E → ℕ) → Prop
  | 0, r => ∀ i, r i = 0
  | n+1, r => ∃ s : Finset E, s.card ≤ m ∧ ∀ t, w.next r s t → Finish w m n t

theorem total_on (r : E → ℕ) (s : Finset E) :
    ∑ i ∈ s, r i ≤ ∑ i, r i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem charge (r : E → ℕ) (s : Finset E) :
    (∑ i, r i) ≤ (∑ i, slow r s i) + s.card := by
  have count : (∑ i : E, if i ∈ s then 1 else 0 : ℕ) = s.card := by
    rw [← sum_filter]
    simp
  rw [← count,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ s <;> simp [slow,h]; omega

def Ranked (r : E → ℕ) (s : Finset E) :=
  ∀ i ∈ s, ∀ j ∉ s, r j ≤ r i

omit [Fintype E] in
theorem fill_largest (r : E → ℕ) (p : Finset E) (k : ℕ) (lim : k ≤ p.card)
    (s : Finset E) (sub : s ⊆ p) (le : s.card ≤ k)
    (top : Ranked r s) (outside : ∀ i ∉ p, r i = 0) :
    ∃ t, s ⊆ t ∧ t ⊆ p ∧ t.card = k ∧ Ranked r t := by
  by_cases eq : s.card = k
  · exact ⟨s,Subset.rfl,sub,eq,top⟩
  have ne : (p \ s).Nonempty := by
    apply sdiff_nonempty.mpr
    intro rev
    have := card_le_card rev
    omega
  obtain ⟨i,hi,largest⟩ := exists_max_image _ r ne
  obtain ⟨ip,out⟩ := mem_sdiff.mp hi
  have size := card_insert_of_notMem out
  have ranked : Ranked r (insert i s) := by
    intro x hx y hy
    have ys : y ∉ s := fun h => hy (mem_insert_of_mem h)
    rcases mem_insert.mp hx with rfl|hs
    · by_cases yp : y ∈ p
      · exact largest y (mem_sdiff.mpr ⟨yp,ys⟩)
      simp [outside y yp]
    exact top x hs y ys
  obtain ⟨t,a,b,c,d⟩ := fill_largest r p k lim (insert i s) (insert_subset ip sub)
    (by omega) ranked outside
  exact ⟨t,(subset_insert _ _).trans a,b,c,d⟩
termination_by k - s.card
decreasing_by omega

theorem choose_window {r : E → ℕ} (h : Fits m (n+1) r) :
    ∃ s : Finset E, s.card ≤ m ∧ Ranked r s ∧ s.card = min m (univ.filter (fun i => 0 < r i)).card ∧
      Fits m n (slow r s) := by
  let pos := univ.filter (fun i => 0 < r i)
  let urgent := univ.filter (fun i => r i = n+1)
  have incl : urgent ⊆ pos := by
    intro i hi
    simp [pos,(mem_filter.mp hi).2]
  have hu : urgent.card ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [← sum_const_nat (s:=urgent) (f:=r) (fun i hi => (mem_filter.mp hi).2)]
    exact (total_on r urgent).trans h.2
  obtain ⟨s,us,sp,sz,ranked⟩ := fill_largest r pos (min m pos.card)
    (min_le_right _ _) urgent incl (le_min hu (card_le_card incl))
    (fun _ hi j _ => (h.1 j).trans (mem_filter.mp hi).2.ge)
    (fun i hi => by simpa [pos] using hi)
  have small : ∀ i, slow r s i ≤ n := by
    intro i
    have := h.1 i
    by_cases hi : i ∈ s
    · simp [slow,hi]; omega
    have ne : r i ≠ n+1 := fun eq => hi (us (mem_filter.mpr ⟨mem_univ _,eq⟩))
    simp [slow,hi]
    omega
  refine ⟨s,sz.le.trans (min_le_left _ _),ranked,sz,small,?_⟩
  have eq : ∑ i, r i = (∑ i, slow r s i) + s.card := by
    have count : (∑ i : E, if i ∈ s then 1 else 0 : ℕ) = s.card := by
      rw [← sum_filter]
      simp
    rw [← count,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · have hp := (mem_filter.mp (sp hi)).2
      simp [slow,hi]
      omega
    simp [slow,hi]
  by_cases big : m ≤ pos.card
  · have le := h.2
    rw [Nat.mul_succ] at le
    omega
  have same : ∑ i, slow r s i = ∑ i ∈ pos, slow r s i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have z : r i = 0 := by simpa [pos] using hi
    simp [slow,z]
  rw [same]
  exact (sum_le_sum (s:=pos) (fun i _ => small i)).trans
    ((sum_const_nat (s:=pos) (f:=fun _ => n) (fun _ _ => rfl)).le.trans
      (Nat.mul_le_mul_right _ (le_of_not_ge big)))

theorem finish_iff (w : Work E) (m n : ℕ) (r : E → ℕ) :
    Finish w m n r ↔ Fits m n r := by
  induction n generalizing r with
  | zero =>
    rw [Finish]
    exact ⟨fun h => ⟨fun i => (h i).le,by simp [h]⟩,fun h i => Nat.eq_zero_of_le_zero (h.1 i)⟩
  | succ n ih =>
    rw [Finish]
    constructor
    · rintro ⟨s,hs,all⟩
      have h := (ih _).mp (all _ (w.attainable r s))
      constructor
      · intro i
        have := h.1 i
        unfold slow at this
        split at this <;> omega
      have := charge r s
      have := h.2
      rw [Nat.mul_succ]
      omega
    intro h
    obtain ⟨s,hs,_,_,ok⟩ := choose_window h
    refine ⟨s,hs,fun t ht => (ih t).mpr ?_⟩
    have sub := w.progress r s t ht
    exact ⟨fun i => (sub i).trans (ok.1 i),
      (sum_le_sum (fun i _ => sub i)).trans ok.2⟩

theorem deadline (w : Work E) (hm : 0 < m) (n : ℕ) (r : E → ℕ) :
    Finish w m n r ↔ max (univ.sup r) (((∑ i, r i) + m - 1) / m) ≤ n := by
  rw [finish_iff,Fits,max_le_iff,Finset.sup_le_iff,Nat.div_le_iff_le_mul hm,Nat.mul_comm n m]
  simp only [mem_univ,true_implies]
  exact and_congr_right fun _ => by omega

end TST.V10.Schedule
