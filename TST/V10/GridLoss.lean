module

public import TST.V10.ShockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Grid
open Finset
open scoped Classical

open Frontier Filter Topology

/-- Two affordable disjoint supports suffice. A single forced fallback
gives the reverse inequality. -/
theorem one_loss {P E : Type*} [Fintype E] [DecidableEq E] (s : Finset P)
    (c : P → ℝ) (S : P → Finset E) (x : ℝ) (p q : P) (e : E)
    (hp : p ∈ s) (hq : q ∈ s) (a : c p ≤ x) (b : c q ≤ x)
    (d : Disjoint (S p) (S q)) (forced : ∀ i ∈ s, e ∉ S i → x ≤ c i) :
    worst s c S ∅ (fun _ => 1) (k := 1) (by norm_num) = ↑x := by
  apply ext_budget
  intro v
  rw [worst_le,WithTop.coe_le_coe]
  constructor
  · intro h
    obtain ⟨i,hi,dis,le⟩ := h {e} (mem_filter.mpr ⟨mem_univ _,disjoint_empty_left _,by simp [mass]⟩)
    exact (forced i hi (by simpa using dis)).trans le
  · intro le F hF
    rw [empty_union]
    by_cases h : Disjoint (S p) F
    · exact ⟨p,hp,h,a.trans le⟩
    · refine ⟨q,hq,disjoint_left.mpr ?_,b.trans le⟩
      intro i hi hif
      obtain ⟨j,hj,hjf⟩ := not_disjoint_iff.mp h
      have eq := card_le_one.mp (singleton_shock ∅ hF) j hjf i hif
      exact disjoint_left.mp d hj (eq.symm ▸ hi)

inductive Line | A | B | C | D deriving DecidableEq
open Line
abbrev Part := Fin 5
def lines : Finset Line := {A,B,C,D}
def cap : Line → ℝ
  | A => 1
  | B => 6/5
  | C => 7/5
  | D => 8/5
def charge : Line → ℝ → ℝ
  | A,m => 10*m
  | B,m => 11*m
  | C,m => 12*m
  | D,m => 50*m
/-- 0..3 are dedicated components, 4 is the shared dependency. -/
def needs (shared : Bool) : Line → Finset Part
  | A => {0}
  | B => if shared then {1,4} else {1}
  | C => if shared then {2,4} else {2}
  | D => {3}

def guaranteed (shared : Bool) (m : ℝ) :=
  worst (eligible lines cap m) (fun i => charge i m) (needs shared) ∅
    (fun _ => 1) (k := 1) (by norm_num)

theorem at_one (shared : Bool) : guaranteed shared 1 = ↑(11:ℝ) := by
  apply one_loss _ _ _ _ A B (0 : Part)
  · norm_num [eligible,lines,cap]
  · norm_num [eligible,lines,cap]
  · norm_num [charge]
  · norm_num [charge]
  · cases shared <;> decide
  · intro i _ h
    cases i <;> norm_num [charge,needs] at *

theorem right_value (shared : Bool) :
    worst (beyond lines cap 1) (fun i => charge i 1) (needs shared) ∅
      (fun _ => 1) (k := 1) (by norm_num) = ↑(if shared then (50:ℝ) else 12) := by
  cases shared
  · apply one_loss _ _ _ _ B C (1 : Part)
    · norm_num [beyond,lines,cap]
    · norm_num [beyond,lines,cap]
    · norm_num [charge]
    · norm_num [charge]
    · decide
    · intro i hi h
      cases i <;> norm_num [beyond,cap,charge,needs] at *
  · apply one_loss _ _ _ _ B D (4 : Part)
    · norm_num [beyond,lines,cap]
    · norm_num [beyond,lines,cap]
    · norm_num [charge]
    · norm_num [charge]
    · decide
    · intro i hi h
      cases i <;> norm_num [beyond,cap,charge,needs] at *

theorem grid_limit (shared : Bool) :
    Tendsto (guaranteed shared) (𝓝[>] 1) (𝓝 (↑(if shared then (50:ℝ) else 12) : WithTop ℝ)) := by
  rw [← right_value]
  apply worst_limit
  · intro i _
    cases i <;> exact (continuous_const.mul continuous_id).continuousOn
  · norm_num

theorem nominal :
    cost lines cap charge 1 = ↑(10:ℝ) ∧ after lines cap charge 1 = ↑(11:ℝ) := by
  unfold cost after price
  constructor
  · apply le_antisymm
    · exact price_le.mpr ⟨A,by norm_num [eligible,lines,cap],by norm_num [charge]⟩
    · apply Finset.le_inf_iff.mpr
      intro i _
      apply WithTop.coe_le_coe.mpr
      cases i <;> norm_num [charge]
  · apply le_antisymm
    · exact price_le.mpr ⟨B,by norm_num [beyond,lines,cap],by norm_num [charge]⟩
    · apply Finset.le_inf_iff.mpr
      intro i hi
      apply WithTop.coe_le_coe.mpr
      cases i <;> norm_num [charge,beyond,cap] at *

theorem jumps : (11/10-1 : ℝ) = 1/10 ∧ (50/11-1 : ℝ) = 39/11 ∧
    (12/11-1 : ℝ) = 1/11 := by norm_num

end TST.V10.Grid
