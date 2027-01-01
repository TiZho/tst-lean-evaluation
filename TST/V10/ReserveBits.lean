module

public import TST.V10.ReserveSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveBits
open Finset
open scoped Classical


variable {J : Type*} [Fintype J] {q t j : ℕ}

theorem largeGroup (n : J → ℕ) (total : ∑ i, n i = Fintype.card J*q+t)
    (hj : j ≤ Fintype.card J) :
    ∃ s : Finset J, s.card = j ∧ j*q + min j t ≤ ∑ i ∈ s, n i := by
  let H := univ.filter (fun i => q < n i)
  rcases le_total j H.card with l|l
  · obtain ⟨s,hs,e⟩ := exists_subset_card_eq l
    have le := sum_le_sum (s := s) (f := fun _ => q+1) (g := n)
      fun i hi => (mem_filter.mp (hs hi)).2
    simp [e,mul_add] at le
    exact ⟨s,e,by omega⟩
  obtain ⟨s,hs,_,e⟩ := exists_subsuperset_card_eq (subset_univ H) l (by simpa using hj)
  have le : ∑ i ∈ sᶜ, n i ≤ ∑ _i ∈ sᶜ, q := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_compl.mp hi) (hs (mem_filter.mpr ⟨mem_univ _,h⟩))
  have eq := sum_add_sum_compl s n
  rw [total] at eq
  rw [sum_const,smul_eq_mul,card_compl,e,Nat.sub_mul] at le
  have := Nat.mul_le_mul_right q hj
  exact ⟨s,e,by omega⟩

theorem balanced (ht : t ≤ Fintype.card J) (q : ℕ) :
    ∃ n : J → ℕ, (∑ i, n i = Fintype.card J*q+t) ∧
      ∀ s : Finset J, ∑ i ∈ s, n i ≤ s.card*q + min s.card t := by
  obtain ⟨H,_,h⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by simpa using ht : t ≤ _)
  let n := fun i => q + if i ∈ H then 1 else 0
  have eq (s : Finset J) : ∑ i ∈ s, n i = s.card*q + (s ∩ H).card := by
    simp only [n,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter]
    simp [filter_mem_eq_inter]
  refine ⟨n,by rw [eq,univ_inter,h,card_univ],fun s => ?_⟩
  rw [eq,← h]
  exact Nat.add_le_add_left (le_min (card_le_card inter_subset_left)
    (card_le_card inter_subset_right)) _

/-- Feasibility at the level of the group inequalities, with k = card J messages. -/
theorem budget {s u L a : ℝ} (hu : 0 ≤ u) (ht : t ≤ Fintype.card J) :
    (∃ n : J → ℕ, (∑ i, n i = Fintype.card J*q+t) ∧
      0 ≤ a ∧ ∀ g : Finset J, g.Nonempty →
        s + u*(∑ i ∈ g, n i : ℕ) - g.card*L ≤ a) ↔
    0 ≤ a ∧ ∀ j : ℕ, 0 < j → j ≤ Fintype.card J →
      s + u*(j*q+min j t : ℕ) - j*L ≤ a := by
  constructor
  · rintro ⟨n,hn,ha,h⟩
    refine ⟨ha,fun j hj hJ => ?_⟩
    obtain ⟨g,e,l⟩ := largeGroup n hn hJ
    have b := h g (card_pos.mp (e.symm ▸ hj))
    rw [e] at b
    have m := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr l) hu
    linarith
  rintro ⟨ha,h⟩
  obtain ⟨n,hn,le⟩ := balanced ht q
  refine ⟨n,hn,ha,fun g hg => ?_⟩
  have m := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (le g)) hu
  linarith [h _ (card_pos.mpr hg) (card_le_univ g)]

def workshop (k q a : ℕ) : Prop :=
  ∀ j : Fin (k+1), 0 < j.val → 3+2*(j.val*q) ≤ a+j.val*5

instance (k q a : ℕ) : Decidable (workshop k q a) := by unfold workshop; infer_instance

theorem bits :
    workshop 1 8 14 ∧ ¬workshop 1 8 13 ∧ workshop 2 4 9 ∧ ¬workshop 2 4 8 ∧
    workshop 4 2 2 ∧ ¬workshop 4 2 1 ∧ workshop 8 1 0 := by decide +kernel

end TST.V10.ReserveBits
