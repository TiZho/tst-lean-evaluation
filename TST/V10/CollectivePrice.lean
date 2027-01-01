module

public import TST.V10.ReserveCatalogue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Projection
open Finset
open scoped Classical


variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
variable (A : J → I → ℝ) (p : J → ℝ) (b : T → I → ℝ)

/-- The same x has to cover all rows of every alternative. -/
def joint (a : ℝ) :=
  ∃ x : J → ℝ, 0 ≤ x ∧ (∀ t i, b t i ≤ ∑ j, x j*A j i) ∧ dot x p ≤ a

def high (i : I) := univ.sup' univ_nonempty (fun t => b t i)

omit [Fintype I] in
theorem joint_iff (a : ℝ) : joint A p b a ↔ plan A p (high b) a := by
  unfold joint plan
  refine exists_congr fun x => and_congr_right fun _ => and_congr_left fun _ => ?_
  simp only [high,sup'_le_iff,mem_univ,true_implies]
  exact forall_comm

omit [Fintype I] in
theorem upperRow (t : T) (i : I) : b t i ≤ high b i :=
  le_sup' (fun s => b s i) (mem_univ t)

theorem joint_price (hp : 0 ≤ p) (ok : ∃ a, joint A p b a) :
    ∃ q, cert A p q ∧ IsLeast {a | joint A p b a} (dot q (high b)) := by
  simp_rw [joint_iff] at ok ⊢
  exact strong A p hp _ ok

/-- A common worst case exists iff some optimal certificate has all its
    positive rows maximized together. This does not require uniqueness. -/
theorem commonWorst (hp : 0 ≤ p) {a : ℝ} (ha : IsLeast {r | joint A p b r} a) :
    (∃ t, IsLeast {r | plan A p (b t) r} a) ↔
      ∃ q, cert A p q ∧ dot q (high b) = a ∧
        ∃ t, ∀ i, 0 < q i → b t i = high b i := by
  have hn := (joint_iff A p b a).mp ha.1
  have ht (t : T) : plan A p (b t) a := by
    obtain ⟨x,hx,h,l⟩ := ha.1
    exact ⟨x,hx,h t,l⟩
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨q,hq,l⟩ := strong A p hp (b t) ⟨a,ht t⟩
    have e := l.unique h
    have le (i : I) := mul_le_mul_of_nonneg_left (upperRow b t i) (hq.1 i)
    have eq : dot q (high b) = a := le_antisymm (weak A p hn hq)
      (e.ge.trans (sum_le_sum fun i _ => le i))
    refine ⟨q,hq,eq,t,fun i hi => ?_⟩
    by_contra ne
    have lt : dot q (b t) < dot q (high b) := sum_lt_sum (fun j _ => le j)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((upperRow b t i).lt_of_ne ne) hi⟩
    linarith
  rintro ⟨q,hq,eq,t,h⟩
  refine ⟨t,ht t,?_⟩
  intro r hr
  have e : dot q (high b) = dot q (b t) := by
    apply sum_congr rfl
    intro i _
    rcases (show 0 ≤ q i from hq.1 i).eq_or_lt with z|pos
    · simp [← z]
    rw [h i pos]
  exact eq.ge.trans (e.le.trans (weak A p hr hq))

end TST.V10.Projection
