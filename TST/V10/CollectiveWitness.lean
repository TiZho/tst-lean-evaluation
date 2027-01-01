module

public import TST.V10.CollectivePrice
public import TST.V10.ReserveRelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Projection
open Finset
open scoped Classical


variable {I J T S : Type*} [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
  [Fintype S] [Nonempty S]

/-- Formula (7), in decision form. The smaller family selects an arbitrary
    nonempty list of alternatives. Repetitions are harmless. -/
theorem witness_iff (A : J → I → ℝ) (p : J → ℝ) (b : T → I → ℝ)
    (hp : 0 ≤ p) {a : ℝ} (ha : IsLeast {r | joint A p b r} a) (select : S → T) :
    IsLeast {r | joint A p (b ∘ select) r} a ↔
      ∃ q, cert A p q ∧ dot q (high b) = a ∧
        ∀ i, 0 < q i → ∃ j, b (select j) i = high b i := by
  let f := b ∘ select
  have ha' : joint A p f a := by
    obtain ⟨x,hx,h,l⟩ := ha.1
    exact ⟨x,hx,fun j => h (select j),l⟩
  have le (i : I) : high f i ≤ high b i :=
    sup'_le _ _ fun j _ => upperRow b (select j) i
  constructor
  · intro h
    obtain ⟨q,hq,opt⟩ := joint_price A p f hp ⟨a,ha'⟩
    have e : dot q (high f) = a := opt.unique h
    have bound (i : I) := mul_le_mul_of_nonneg_left (le i) (hq.1 i)
    have eq : dot q (high b) = a := le_antisymm
      (weak A p ((joint_iff A p b a).mp ha.1) hq)
      (e.ge.trans (sum_le_sum fun i _ => bound i))
    refine ⟨q,hq,eq,fun i hi => ?_⟩
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => f j i)
    change high f i = b (select j) i at hj
    refine ⟨j,?_⟩
    rw [← hj]
    by_contra ne
    have lt : dot q (high f) < dot q (high b) := sum_lt_sum (fun k _ => bound k)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((le i).lt_of_ne ne) hi⟩
    linarith
  rintro ⟨q,hq,eq,h⟩
  refine ⟨ha',?_⟩
  intro r hr
  have e : dot q (high b) = dot q (high f) := by
    apply sum_congr rfl
    intro i _
    rcases (show 0 ≤ q i from hq.1 i).eq_or_lt with z|pos
    · simp [← z]
    obtain ⟨j,m⟩ := h i pos
    have l : high b i ≤ high f i := m.ge.trans (upperRow f j i)
    rw [le_antisymm l (le i)]
  exact eq.ge.trans (e.le.trans (weak A p ((joint_iff A p f r).mp hr) hq))

end TST.V10.Projection

namespace TST.V10.ReserveRelay
open Finset ReserveFan
open scoped Classical

/-- Sharpness of the factor in (8) on the specialized unit axes. -/
theorem axes_price {E : Type*} [Fintype E] (o : E) (s : Finset E) (hs : s.Nonempty) :
    IsLeast (dedicated o s 1 0) (s.card : ℝ) := by
  have l := onePlan o s hs zero_le_one le_rfl le_rfl zero_le_one
  rwa [show price s.card 1 0 = (s.card : ℝ) by simp [price]] at l

/-- Joint test proposed on page 26. The affordability conclusion quantifies
    over actual preparations, including the endpoint of the safe interval. -/
theorem three_test {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (3/2)) :
    let B := dedicated (0 : Fin 3) univ (transmission x) (3/4)
    IsLeast (triangle x) (upstream x) ∧ upstream x < 3 ∧
    (∀ i : Fin 3, IsLeast (dedicated (0 : Fin 3) {i} (transmission x) (3/4)) (1/4)) ∧
    IsLeast B (downstream 3 x) ∧
    ((∃ a ∈ B, a ≤ 3/8) ↔ x ≤ 21/16) ∧
    downstream 3 (5/4) < 3/8 ∧
    ∀ h : ℝ, 0 < h → downstream 3 (5/4-h) = downstream 3 (5/4) ∧
      downstream 3 (5/4+h) - downstream 3 (5/4) = 2*h := by
  intro B
  obtain ⟨a,b,c,d⟩ := relay (0 : Fin 3) univ univ_nonempty hx
  have e : IsLeast B (downstream 3 x) := by simpa [B] using d
  refine ⟨a,b,fun i => c i (mem_univ i),e,?_,(onset 3).2.1,?_⟩
  · rw [← three.1 x]
    exact ⟨by rintro ⟨v,hv,l⟩; exact (e.2 hv).trans l,fun l => ⟨_,e.1,l⟩⟩
  simpa only [show (3:ℝ)-1 = 2 by norm_num] using (onset 3).2.2

end TST.V10.ReserveRelay
