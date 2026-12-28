module

public import TST.V10.ShockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P E : Type*} [DecidableEq E] (s : Finset P) (S : P → Finset E)
  (U : Finset E) (w : E → ℝ)

omit [DecidableEq E] in
theorem mass_mono (hw : ∀ e, 0 ≤ w e) {A B : Finset E} (h : A ⊆ B) :
    mass w A ≤ mass w B :=
  sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hw e)

omit [DecidableEq E] in
theorem hits_mono {A B : Finset E} (h : A ⊆ B) (ha : hits s S A) : hits s S B :=
  fun p hp d => ha p hp (disjoint_of_subset_right h d)

variable [Fintype E]

def cuts := univ.filter (fun K : Finset E => Minimal (hits s S) K)

omit [DecidableEq E] in
theorem cut_inside (h : hits s S U) : ∃ K ∈ cuts s S, K ⊆ U := by
  let T := univ.filter (hits s S)
  obtain ⟨K,hK,hm⟩ := T.exists_le_minimal (a := U) (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨K,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm.1).2,?_⟩,hK⟩
  exact fun _ ha => hm.2 (mem_filter.mpr ⟨mem_univ _,ha⟩)

variable (hw : ∀ e, 0 ≤ w e)
include hw

/-- A minimal cut is computed once on the intact affordable catalogue. -/
theorem residual :
    radius s S U w = price (cuts s S) (fun K => mass w (K \ U)) := by
  apply ext_budget
  intro b
  rw [radius_le,price_le]
  constructor
  · rintro ⟨F,hF,h⟩
    obtain ⟨K,hK,hsub⟩ := cut_inside s S _ h
    refine ⟨K,hK,le_trans (mass_mono w hw ?_) (mem_filter.mp hF).2.2⟩
    intro e he
    obtain ⟨a,n⟩ := mem_sdiff.mp he
    exact (mem_union.mp (hsub a)).resolve_left n
  · rintro ⟨K,hK,h⟩
    refine ⟨K \ U,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_,h⟩,?_⟩
    · exact fun _ he hf => (mem_sdiff.mp hf).2 he
    · apply hits_mono s S _ (mem_filter.mp hK).2.1
      intro e he
      by_cases a : e ∈ U
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he,a⟩)

omit hw [Fintype E] in
theorem split_cut (K D : Finset E) (hd : D ⊆ U) :
    mass w (K \ (U \ D)) = mass w (K \ U) + mass w (K ∩ D) := by
  have eq : K \ (U \ D) = (K \ U) ∪ (K ∩ D) := by
    ext e
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [eq,mass,sum_union]
  · rfl
  · exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (hd (mem_inter.mp b).2)

theorem repaired (D : Finset E) (hd : D ⊆ U) :
    radius s S (U \ D) w =
      price (cuts s S) (fun K => mass w (K \ U) + mass w (K ∩ D)) := by
  rw [residual s S _ w hw]
  exact congrArg (price (cuts s S)) (funext fun K => split_cut U w K D hd)

def feasibleRepairs (k : ℝ) :=
  U.powerset.filter fun D => ∀ K ∈ cuts s S, k < mass w (K \ U) + mass w (K ∩ D)

theorem repair_iff (k : ℝ) (D : Finset E) :
    D ∈ feasibleRepairs s S U w k ↔ D ⊆ U ∧ (k : WithTop ℝ) < radius s S (U \ D) w := by
  rw [feasibleRepairs,mem_filter,mem_powerset]
  apply and_congr_right
  intro hd
  rw [repaired s S U w hw D hd,price,Finset.lt_inf_iff (WithTop.coe_lt_top k)]
  simp only [WithTop.coe_lt_coe]

theorem repair_price (k : ℝ) (a : E → ℝ) (b : ℝ) :
    price (feasibleRepairs s S U w k) (mass a) ≤ ↑b ↔
      ∃ D ⊆ U, (k : WithTop ℝ) < radius s S (U \ D) w ∧ mass a D ≤ b := by
  simp only [price_le,repair_iff s S U w hw,and_assoc]

theorem radius_anti {V : Finset E} (h : U ⊆ V) :
    radius s S V w ≤ radius s S U w := by
  rw [residual s S _ w hw,residual s S _ w hw]
  apply Finset.le_inf_iff.mpr
  intro K hK
  refine price_le.mpr ⟨K,hK,mass_mono w hw ?_⟩
  intro e he
  obtain ⟨a,b⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨a,fun z => b (h z)⟩

theorem finite_repair (k : ℝ) (a : E → ℝ) :
    price (feasibleRepairs s S U w k) (mass a) ≠ ⊤ ↔
      (k : WithTop ℝ) < radius s S ∅ w := by
  rw [ne_eq,price_top,← ne_eq,← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨D,hD⟩
    exact ((repair_iff s S U w hw k D).mp hD).2.trans_le
      (radius_anti s S ∅ w hw (empty_subset _))
  · intro h
    exact ⟨U,(repair_iff s S U w hw k U).mpr ⟨Subset.rfl,by simpa using h⟩⟩

end TST.V10.Frontier
