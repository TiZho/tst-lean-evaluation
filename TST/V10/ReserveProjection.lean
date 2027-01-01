module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Projection
open Finset
open scoped Classical


variable {I J : Type*} [Fintype I]

def dot (w b : I → ℝ) := ∑ i, w i * b i
def combine (w u : I → ℝ) (a c : ℝ) : I → ℝ := fun i => a*w i + c*u i

theorem distribute (w u b : I → ℝ) (a c : ℝ) :
    dot (combine w u a c) b = a*dot w b+c*dot u b := by
  simp only [dot,combine,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

/-- Retain upper bounds, and pair each lower bound with each strict upper bound. -/
def eliminate (W : Finset (I → ℝ)) (v : I → ℝ) :=
  W.filter (fun w => dot w v ≤ 0) ∪
  (((W.filter fun w => 0 < dot w v) ×ˢ (W.filter fun w => dot w v < 0)).image
    (fun p => combine p.1 p.2 (-dot p.2 v) (dot p.1 v)))

theorem step (W : Finset (I → ℝ)) (v b : I → ℝ) :
    (∃ x : ℝ, 0 ≤ x ∧ ∀ w ∈ W, dot w b ≤ x*dot w v) ↔
      ∀ w ∈ eliminate W v, dot w b ≤ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩ w hw
    rcases mem_union.mp hw with l|l
    · obtain ⟨m,e⟩ := mem_filter.mp l
      exact (h w m).trans (mul_nonpos_of_nonneg_of_nonpos hx e)
    obtain ⟨⟨u,t⟩,m,rfl⟩ := mem_image.mp l
    simp only [mem_product,mem_filter] at m
    rw [distribute]
    nlinarith only [mul_le_mul_of_nonneg_left (h u m.1.1) (neg_nonneg.mpr m.2.2.le),
      mul_le_mul_of_nonneg_left (h t m.2.1) m.1.2.le]
  intro h
  let S := insert (0 : ℝ) ((W.filter fun u => 0 < dot u v).image
    (fun u => dot u b / dot u v))
  have ne : S.Nonempty := ⟨0,mem_insert_self _ _⟩
  refine ⟨S.max' ne,le_max' _ _ (mem_insert_self _ _),?_⟩
  intro w hw
  rcases lt_trichotomy 0 (dot w v) with pos|e|neg
  · apply (div_le_iff₀ pos).mp
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,pos⟩,rfl⟩)
  · rw [← e,mul_zero]
    exact h _ (mem_union_left _ (mem_filter.mpr ⟨hw,e.ge⟩))
  apply (le_div_iff_of_neg neg).mp
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact div_nonneg_of_nonpos (h _ (mem_union_left _ (mem_filter.mpr ⟨hw,neg.le⟩))) neg.le
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨mu,pos⟩ := mem_filter.mp hu
  have l : dot (combine u w (-dot w v) (dot u v)) b ≤ 0 := by
    apply h
    apply mem_union_right
    exact mem_image.mpr ⟨(u,w),mem_product.mpr ⟨mem_filter.mpr ⟨mu,pos⟩,
      mem_filter.mpr ⟨hw,neg⟩⟩,rfl⟩
  rw [distribute] at l
  rw [div_le_iff₀ pos,div_mul_eq_mul_div,le_div_iff_of_neg neg]
  linarith

variable (A : J → I → ℝ)
def feasible (s : Finset J) (b : I → ℝ) :=
  ∃ x : J → ℝ, 0 ≤ x ∧ ∀ i, b i ≤ ∑ j ∈ s, x j * A j i

theorem projection (s : Finset J) :
    ∃ W : Finset (I → ℝ),
      (∀ w ∈ W, 0 ≤ w ∧ ∀ j ∈ s, dot w (A j) ≤ 0) ∧
      ∀ b, feasible A s b ↔ ∀ w ∈ W, dot w b ≤ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let e := fun i k : I => if i = k then (1 : ℝ) else 0
    refine ⟨univ.image e,?_,?_⟩
    · simp only [forall_mem_image]
      intro i _
      exact ⟨fun k => by simp [e]; split <;> simp,by simp⟩
    intro b
    simp [feasible,dot,e,ite_mul]
    exact fun _ => ⟨0,le_rfl⟩
  | @insert j s hj ih =>
    obtain ⟨W,hw,eq⟩ := ih
    refine ⟨eliminate W (A j),?_,?_⟩
    · intro w h
      rcases mem_union.mp h with l|l
      · obtain ⟨m,e⟩ := mem_filter.mp l
        exact ⟨(hw w m).1,by simp [e]; exact (hw w m).2⟩
      obtain ⟨⟨u,t⟩,m,rfl⟩ := mem_image.mp l
      simp only [mem_product,mem_filter] at m
      have pu := m.1.2.le
      have pt := neg_nonneg.mpr m.2.2.le
      refine ⟨fun i => add_nonneg (mul_nonneg pt ((hw u m.1.1).1 i))
        (mul_nonneg pu ((hw t m.2.1).1 i)),?_⟩
      intro k hk
      rw [distribute]
      rcases mem_insert.mp hk with rfl|l
      · exact le_of_eq (by ring)
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos pt ((hw u m.1.1).2 k l))
        (mul_nonpos_of_nonneg_of_nonpos pu ((hw t m.2.1).2 k l))
    intro b
    rw [← step]
    have sub (x : ℝ) : feasible A s (fun i => b i-x*A j i) ↔
        ∀ w ∈ W, dot w b ≤ x*dot w (A j) := by
      rw [eq]
      refine forall_congr' fun w => forall_congr' fun _ => ?_
      simp only [dot,mul_sub,sum_sub_distrib,mul_sum,sub_nonpos]
      simp only [mul_left_comm x]
    simp_rw [← sub]
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨x j,hx j,x,hx,fun i => ?_⟩
      have l := h i
      rw [sum_insert hj] at l
      linarith
    rintro ⟨a,ha,x,hx,h⟩
    refine ⟨Function.update x j a,fun k => ?_,fun i => ?_⟩
    · by_cases e : k = j
      · simpa [e] using ha
      simpa [e] using hx k
    rw [sum_insert hj,Function.update_self]
    have e : ∑ k ∈ s, Function.update x j a k * A k i = ∑ k ∈ s, x k * A k i :=
      sum_congr rfl fun k hk => by simp [ne_of_mem_of_not_mem hk hj]
    rw [e]
    linarith [h i]

end TST.V10.Projection
