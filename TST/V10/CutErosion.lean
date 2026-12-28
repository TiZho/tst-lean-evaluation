module

public import TST.V10.Restoration
public import TST.V10.InterfaceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P E : Type*} [DecidableEq E] [Fintype E] (s : Finset P) (S : P → Finset E)
  (U V : Finset E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
include hw

/-- Page 15. The change in the minimum depends on the gaps of *all* cuts. -/
theorem erosion (dis : Disjoint U V) (ne : (cuts s S).Nonempty) :
    ∃ a b : ℝ, radius s S U w = ↑a ∧ radius s S (U ∪ V) w = ↑b ∧
      a-b = (cuts s S).sup' ne (fun K => mass w (K ∩ V) - (mass w (K \ U) - a)) ∧
      0 ≤ a-b ∧ a-b ≤ mass w V := by
  have split (K : Finset E) :
      mass w (K \ U) = mass w (K \ (U ∪ V)) + mass w (K ∩ V) := by
    have e : (U ∪ V) \ V = U := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp dis h⟩⟩
    simpa only [e] using split_cut (U ∪ V) w K V (subset_union_right)
  obtain ⟨i,hi,mi⟩ := (cuts s S).exists_min_image (fun K => mass w (K \ U)) ne
  obtain ⟨j,hj,mj⟩ := (cuts s S).exists_min_image (fun K => mass w (K \ (U ∪ V))) ne
  have eq (W K : Finset E) (hk : K ∈ cuts s S)
      (hm : ∀ L ∈ cuts s S, mass w (K \ W) ≤ mass w (L \ W)) :
      radius s S W w = ↑(mass w (K \ W)) := by
    rw [residual s S W w hw]
    exact le_antisymm (price_le.mpr ⟨K,hk,le_rfl⟩)
      (Finset.le_inf_iff.mpr fun L hl => WithTop.coe_le_coe.mpr (hm L hl))
  refine ⟨_,_,eq U i hi mi,eq (U ∪ V) j hj mj,?_,?_,?_⟩
  · apply le_antisymm
    · apply (le_sup'_iff _).mpr
      exact ⟨j,hj,by linarith [split j]⟩
    · apply (sup'_le_iff _ _).mpr
      intro K hk
      linarith [split K,mj K hk]
  · have h := radius_anti s S U w hw (V := U ∪ V) subset_union_left
    rw [eq U i hi mi,eq (U ∪ V) j hj mj,WithTop.coe_le_coe] at h
    exact sub_nonneg.mpr h
  · have bound := mass_mono w hw (show j ∩ V ⊆ V from inter_subset_right)
    linarith [split j,mi j hj]

end TST.V10.Frontier
