module

public import TST.V10.GridLoss
public import TST.V10.Restoration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Grid
open Finset
open scoped Classical

open Frontier Line

def lost : Finset Part := {0,4}
def affordable := cheap (eligible lines cap 1) (fun i => charge i 1) 12
def bill (i : Part) : ℝ := if i = 4 then 3 else 4

theorem repair_radius (D : Finset Part) (hd : D ⊆ lost) :
    radius affordable (needs true) (lost \ D) (fun _ => 1) = ↑(D.card : ℝ) := by
  apply ext_budget
  intro b
  rw [radius_le,WithTop.coe_le_coe]
  constructor
  · rintro ⟨F,hF,h⟩
    have le : mass (fun _ => 1) F ≤ b := (mem_filter.mp hF).2.2
    have fa : 0 ∈ D → 0 ∈ F := by
      intro a
      have ha := h A (by norm_num [affordable,cheap,eligible,lines,charge,cap])
      simpa [needs,a] using ha
    have fr : 4 ∈ D → 4 ∉ F → 1 ∈ F ∧ 2 ∈ F := by
      intro r out
      have hb := h B (by norm_num [affordable,cheap,eligible,lines,charge,cap])
      have hc := h C (by norm_num [affordable,cheap,eligible,lines,charge,cap])
      constructor
      · simpa [needs,r,out,lost] using hb
      · simpa [needs,r,out,lost] using hc
    have cards : D.card ≤ F.card := by
      by_cases sub : D ⊆ F
      · exact card_le_card sub
      obtain ⟨i,hi,hout⟩ := not_subset.mp sub
      have m := hd hi
      simp only [lost,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact (hout (fa hi)).elim
      obtain ⟨p,q⟩ := fr hi hout
      have low : ({1,2} : Finset Part) ⊆ F := insert_subset p (singleton_subset_iff.mpr q)
      exact (card_le_card hd).trans ((show lost.card ≤ ({1,2} : Finset Part).card by decide).trans
        (card_le_card low))
    simp [mass] at le
    exact le_trans (by exact_mod_cast cards : (D.card : ℝ) ≤ F.card) le
  · intro le
    refine ⟨D,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr
      (fun _ h => (mem_sdiff.mp h).2),by simpa [mass] using le⟩,?_⟩
    rw [sdiff_union_of_subset hd]
    intro i hi
    have bound : charge i 1 ≤ 12 := (mem_filter.mp hi).2
    cases i
    · simp [needs,lost]
    · simp [needs,lost]
    · simp [needs,lost]
    · norm_num [charge] at bound

def repairCost (k : ℝ) :=
  price (feasibleRepairs affordable (needs true) lost (fun _ => 1) k) (mass bill)

theorem repair_budget (k b : ℝ) :
    repairCost k ≤ ↑b ↔ ∃ D ⊆ lost, k < (D.card : ℝ) ∧ mass bill D ≤ b := by
  unfold repairCost
  rw [repair_price _ _ _ _ (by intro; norm_num)]
  exact exists_congr fun D => and_congr_right fun hd => by rw [repair_radius D hd,
    WithTop.coe_lt_coe]

theorem repair_costs : repairCost 0 = ↑(3:ℝ) ∧ repairCost 1 = ↑(7:ℝ) := by
  constructor
  · apply ext_budget
    intro b
    rw [repair_budget,WithTop.coe_le_coe]
    constructor
    · rintro ⟨D,_,pos,h⟩
      have ne : D.Nonempty := card_pos.mp (by exact_mod_cast pos)
      obtain ⟨i,hi⟩ := ne
      have le := mass_mono bill (by intro; unfold bill; split <;> norm_num)
        (singleton_subset_iff.mpr hi)
      have lo : 3 ≤ mass bill {i} := by simp [mass,bill]; split <;> norm_num
      exact lo.trans (le.trans h)
    · intro h
      exact ⟨{4},by simp [lost],by norm_num,by simpa [mass,bill] using h⟩
  · apply ext_budget
    intro b
    rw [repair_budget,WithTop.coe_le_coe]
    constructor
    · rintro ⟨D,hd,pos,h⟩
      have two : 1 < D.card := by exact_mod_cast pos
      have e : D = lost := eq_of_subset_of_card_le hd
        ((show lost.card = 2 by decide).le.trans two)
      rw [e] at h
      norm_num [mass,bill,lost,sum_insert] at h
      exact h
    · intro h
      exact ⟨lost,Subset.rfl,by norm_num [lost],by norm_num [mass,bill,lost,sum_insert]; exact h⟩

end TST.V10.Grid
