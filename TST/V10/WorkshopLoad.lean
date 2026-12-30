module

public import TST.V10.BranchLoad
public import TST.V10.ThermalDeadline
public import TST.V10.ModeStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Workshop
open Finset
open scoped Classical

/-! Pages 13–15. Two leaves under a common root. Job numbers are
topological, with local groups numbered 1 and 2. -/
open Branches

def paths (same : Bool) : Bool → Finset ℕ
  | false => {0,1,3}
  | true => if same then {0,1,4} else {0,2,5}

def dependency (a b : ℕ) :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 3 ∨ b = 4)) ∨ (a = 2 ∧ b = 5)

theorem parents (same i : Bool) (a b : ℕ) (hb : b ∈ paths same i)
    (h : dependency a b) : a ∈ paths same i ∧ a < b := by
  cases i <;> cases same <;> simp [paths,dependency] at * <;> omega

theorem pair_work (same : Bool) : (tasks (paths same)).card = if same then 4 else 5 := by
  have eq : tasks (paths same) = paths same false ∪ paths same true := by
    ext j
    simp [tasks,or_comm]
  rw [eq]
  cases same <;> decide

theorem throughput (same : Bool) (R : ℝ) (hr : 0 ≤ R) :
    serial (paths same) (fun _ => 4) (fun _ => 1) dependency R ↔
      (if same then (1:ℝ) else 5/4) ≤ R := by
  rw [rate_iff _ _ _ _ hr (by intros; norm_num) (by intros; norm_num) (parents same)]
  have eq : dueAt (paths same) (fun _ => 4) 4 = tasks (paths same) := by
    simp [dueAt,tasks]
  simp only [eq,sum_const,nsmul_eq_mul,mul_one,pair_work]
  cases same <;> norm_num

theorem overload :
    serial (paths true) (fun _ => 4) (fun _ => 1) dependency 1 ∧
    ¬ serial (paths false) (fun _ => 4) (fun _ => 1) dependency 1 := by
  rw [throughput _ _ (by norm_num),throughput _ _ (by norm_num)]
  norm_num

theorem late_job :
    Thermal.Safe true 80 71 1 2 1 10 (4+1) ∧
    ¬ Thermal.Safe true 80 71 1 2 1 10 (5+1) := by
  constructor
  · rw [Thermal.peak_iff _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num [Thermal.threshold,min_def]
  rw [Thermal.peak_iff _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [Thermal.threshold,min_def]

open Hysteresis

def trace : List ℝ := [66,67,66,67,66,67,64,64,64,64]

def detailed (l : ℝ) : Bool → List ℝ → ℕ
  | _, [] => 0
  | m, x::xs => (if next l 67 m x then 1 else 0) + detailed l (next l 67 m x) xs

def bill (l : ℝ) :=
  trace.length + 4 * detailed l false trace + 2 * changes l 67 false trace

theorem fewer_switches :
    changes 66 67 false trace = 6 ∧ changes 65 67 false trace = 2 ∧
    detailed 66 false trace = 3 ∧ detailed 65 false trace = 5 ∧
    bill 66 = 34 ∧ bill 65 = 34 := by
  norm_num [bill,trace,detailed,changes,Hysteresis.next]

end TST.V10.Workshop
