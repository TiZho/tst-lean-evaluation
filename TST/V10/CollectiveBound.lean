module

public import TST.V10.CollectiveHelly
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.GroupTest
open Finset
open scoped Classical


open Module
variable {E T : Type*} (Z : T → Set (E → ℝ)) (C : (E → ℝ) →ₗ[ℝ] ℝ)
variable (cv : ∀ i, Convex ℝ (Z i))
  (up : ∀ i x y, x ∈ Z i → x ≤ y → y ∈ Z i)
include cv up

/-- All r-groups cost at most L. Average their plans once per covered future. -/
theorem average (s : Finset T) {r : ℕ} (hr : 0 < r) (hs : r ≤ s.card) {L : ℝ}
    (plans : ∀ u ⊆ s, u.card = r → ∃ z, 0 ≤ z ∧ covers Z u z ∧ C z ≤ L) :
    ∃ z, covers Z s z ∧ r * C z ≤ s.card * L := by
  let P := s.powersetCard r
  let k := (s.card-1).choose (r-1)
  have kp : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k from Nat.choose_pos (by omega))
  have pick : ∀ u, ∃ z, u ∈ P → 0 ≤ z ∧ covers Z u z ∧ C z ≤ L := by
    intro u
    by_cases h : u ∈ P
    · obtain ⟨l,e⟩ := mem_powersetCard.mp h
      obtain ⟨x,hx⟩ := plans u l e
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose z hz using pick
  let w := 1/(k : ℝ)
  have wn : 0 ≤ w := div_nonneg zero_le_one kp.le
  refine ⟨∑ u ∈ P, w • z u,?_,?_⟩
  · intro i hi
    let Q := P.filter ({i} ⊆ ·)
    have card : Q.card = k := by
      simpa [Q,P,k] using card_filter_powersetCard_subset ({i} : Finset T) s r
        (by simpa) (by simpa)
    have eq : ∑ _u ∈ Q, w = 1 := by
      rw [sum_const,nsmul_eq_mul,card]
      unfold w
      field_simp
    apply up i (∑ u ∈ Q, w • z u)
    · apply (cv i).sum_mem (fun _ _ => wn) eq
      intro u hu
      obtain ⟨m,l⟩ := mem_filter.mp hu
      exact (hz u m).2.1 i (singleton_subset_iff.mp l)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u m _ =>
      fun j => mul_nonneg wn ((hz u m).1 j)
  have id : s.card * k = P.card * r := by
    rw [show P.card = _ from card_powersetCard r s]
    simpa [k,Nat.sub_add_cancel hr,Nat.sub_add_cancel (hr.trans_le hs)] using
      Nat.add_one_mul_choose_eq (s.card-1) (r-1)
  have cast : (s.card : ℝ) * k = (P.card : ℝ)*r := by exact_mod_cast id
  rw [map_sum]
  have le : ∑ u ∈ P, C (w • z u) ≤ ∑ _u ∈ P, w*L := by
    apply sum_le_sum
    intro u m
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hz u m).2.2 wn
  rw [sum_const,nsmul_eq_mul] at le
  refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg r)).trans_eq ?_
  unfold w
  field_simp
  nlinarith [congrArg (fun x => x*L) cast]

theorem dimensionBound [Fintype E] (s : Finset T) {r : ℕ}
    (hr : 0 < r) (rd : r ≤ Fintype.card E) (rs : r ≤ s.card)
    {L : ℝ} (hl : 0 ≤ L)
    (plans : ∀ u ⊆ s, u.card ≤ r → ∃ z, 0 ≤ z ∧ covers Z u z ∧ C z ≤ L)
    (x : E → ℝ) (hx : covers Z s x) (opt : ∀ y, covers Z s y → C x ≤ C y) :
    r * C x ≤ (min (Fintype.card E) s.card : ℕ) * L := by
  have convex (a : ℝ) : Convex ℝ {y | C y < a} := by
    exact (convex_Iio a).linear_preimage C
  obtain ⟨u,sub,k,_,best⟩ := witness Z s cv C convex hx opt
  rw [finrank_pi] at k
  rcases le_total u.card r with h|h
  · obtain ⟨z,_,m,l⟩ := plans u sub h
    exact (mul_le_mul_of_nonneg_left ((best z m).trans l) (Nat.cast_nonneg r)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_min rd rs)) hl)
  obtain ⟨z,m,l⟩ := average Z C cv up u hr h
    (fun v hv e => plans v (hv.trans sub) e.le)
  exact (mul_le_mul_of_nonneg_left (best z m) (Nat.cast_nonneg r)).trans
    (l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_min k (card_le_card sub))) hl))

end TST.V10.GroupTest
