module

public import TST.V10.BankPriority
public import TST.V10.Reinforcement
public import TST.V10.CollectiveRank
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open SafetyGame Schedule Trust

/-- Ranks are 3, 2, 1, 0 at S, P, R, G respectively. All other natural
ranks are harmless extensions. No activation is needed to maintain G. -/
def teams : Work Bool where
  next := fun r s t => ∀ i, t i = slow r s i ∨ (i ∈ s ∧ r i = 2 ∧ t i = 0)
  progress := by
    intro r s t ok i
    rcases ok i with eq|⟨_,_,eq⟩
    · exact eq.le
    exact eq.le.trans (Nat.zero_le _)
  attainable := fun _ _ _ => Or.inl rfl

def sites (m : ℕ) (contract : (Bool → ℕ) → Prop) :
    Game (Bool → ℕ) (Finset Bool) (Bool → ℕ) where
  allowed := Set.univ
  legal := fun _ s => s.card ≤ m
  possible := teams.next
  nonempty := fun r s _ => ⟨_,teams.attainable r s⟩
  next := fun _ _ t => t
  safe := fun r _ _ => contract r

def qualified (m : ℕ) (ok : Prop) := sites m (fun r => (∀ i, r i = 0) ∧ ok)

theorem qualified_iff (m : ℕ) (ok : Prop) (r : Bool → ℕ) :
    r ∈ (qualified m ok).kernel ↔ (∀ i, r i = 0) ∧ ok := by
  constructor
  · intro h
    obtain ⟨_,s,_,all⟩ := h 1
    exact (all _ (teams.attainable r s)).1
  intro h
  apply (sites m (fun r => (∀ i, r i = 0) ∧ ok)).greatest
    (W:={x | (∀ i, x i = 0) ∧ ok}) _ h
  rintro x ⟨z,good⟩
  refine ⟨Set.mem_univ _,∅,by simp [sites],fun t ht => ⟨⟨z,good⟩,?_,good⟩⟩
  intro i
  exact Nat.eq_zero_of_le_zero ((teams.progress x ∅ t ht i).trans (by simp [slow,z]))

theorem completion (m : ℕ) (ok : Prop) (n : ℕ) (r : Bool → ℕ) :
    r ∈ basin (sites m (fun _ => True)) (qualified m ok) n ↔
      ok ∧ Finish teams m n r := by
  induction n generalizing r with
  | zero => rw [basin,qualified_iff,Finish,and_comm]
  | succ n ih =>
    rw [progress,Finish]
    constructor
    · rintro (done|⟨_,s,hs,all⟩)
      · obtain ⟨z,h⟩ := (qualified_iff ..).mp done
        refine ⟨h,∅,by simp,fun t ht => (ih t).mp ?_ |>.2⟩
        have eq : t = r := by
          funext i
          exact le_antisymm ((teams.progress r ∅ t ht i).trans (by simp [slow]))
            ((z i).le.trans (Nat.zero_le _))
        rw [eq]
        exact (ih r).mpr ⟨h,(finish_iff ..).mpr ⟨fun i => by simp [z],by simp [z]⟩⟩
      exact ⟨((ih _).mp (all _ (teams.attainable r s)).2).1,
        s,hs,fun t ht => ((ih t).mp (all t ht).2).2⟩
    rintro ⟨h,s,hs,all⟩
    exact Or.inr ⟨Set.mem_univ _,s,hs,fun t ht => ⟨trivial,(ih t).mpr ⟨h,all t ht⟩⟩⟩

theorem installation {δ v w : ℝ} (sig : Bool) (hi : δ ≤ 2) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (m n : ℕ) :
    (∃ π, reaches (sites m (fun _ => True)) (qualified m (both sig δ v w 2))
      n π [] (fun _ => 3)) ↔
      (sig = true ∨ 120*δ/(10-δ) ≤ v ∨ 120*δ/(10-δ) ≤ w) ∧ 3 ≤ n ∧ 6 ≤ m*n := by
  rw [← reinforce_iff,completion,two_centres sig hi hv hw,finish_iff,Fits]
  simp

end TST.V10.Bank
