module

public import TST.V10.BankInvestment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Route State Trust SafetyGame

/-- At level two, only the complete report can distinguish the three
singleton survivors. Its latency and the capacity of C are now variable. -/
def delayed (δ v : ℝ) : Game State (Bool × Bool) Bool :=
  { bank false false 2 with
    safe := fun x _ _ => equipped (installed x) 2 ∧ Serve id 2 (ready (1+δ) 4 0 v) }

variable {δ v : ℝ}

theorem recovered (hi : δ ≤ 2) (hv : 0 ≤ v) (h : 120*δ/(10-δ) ≤ v) :
    delayed δ v = bank false false 2 := by
  have ok := (extra_C hi hv).mpr h
  have eq : (fun (x : State) (_ : Bool × Bool) (_ : Bool) =>
      equipped (installed x) 2 ∧ Serve id 2 (ready (1+δ) 4 0 v)) =
      (bank false false 2).safe := by
    funext x a o
    exact propext ((and_iff_left ok).trans (local_level x 2))
  unfold delayed
  rw [eq]

theorem durable_iff (hi : δ ≤ 2) (hv : 0 ≤ v) :
    (delayed δ v).kernel.Nonempty ↔ 120*δ/(10-δ) ≤ v := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,a,_,out⟩ := (show x ∈ (delayed δ v).step (delayed δ v).kernel by
      exact (delayed δ v).fixed.subset h)
    exact (extra_C hi hv).mp (out false trivial).1.2
  · intro h
    rw [recovered hi hv h,(kernels false false).2]
    exact ⟨G,by simp [goal]⟩

theorem delayed_rank (hi : δ ≤ 2) (hv : 0 ≤ v) :
    (∃ n π, reaches (bank false false 1) (delayed δ v) n π [] S) ↔
      120*δ/(10-δ) ≤ v := by
  constructor
  · rintro ⟨n,π,h⟩
    apply (durable_iff hi hv).mp
    have reach := necessary _ _ n π [] S h
    suffices ∀ x ∈ basin (bank false false 1) (delayed δ v) n,
        (delayed δ v).kernel.Nonempty from this S reach
    clear reach h
    induction n with
    | zero => exact fun x hx => ⟨x,hx⟩
    | succ i ih =>
      rw [progress]
      rintro x (done|⟨_,a,_,all⟩)
      · exact ⟨x,done⟩
      · exact ih _ (all false trivial).2
  · intro h
    rw [recovered hi hv h]
    exact ⟨3,three_windows.1⟩

theorem one_minute (hv : 0 ≤ v) :
    (delayed 1 v).kernel.Nonempty ↔ 40/3 ≤ v := by
  rw [durable_iff (by norm_num) hv]
  norm_num

/-- Page 21. A reversible advance on B alone consumes the preparation
budget even when the final answer selects A. -/
theorem advance (u : ℝ) :
    (∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a ≤ u ∧ Serve bit 1
      (fun p => match p with
        | A => 4 + 7 ≤ (12 : ℝ)
        | B => 4 + 9 - a ≤ 12
        | C => 4 + 11 ≤ (12 : ℝ))) ↔ 1 ≤ u := by
  simp only [one_bit]
  constructor
  · rintro ⟨a,_,_,le,_,h|h⟩ <;> linarith
  · intro hu
    exact ⟨1,by norm_num,le_rfl,hu,by norm_num⟩

end TST.V10.Bank
