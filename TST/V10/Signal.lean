module

public import TST.V10.Envelope
public import TST.V10.Loop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Signal
open Preparation TwoSites

/-- First bit: location of the larger stock. Second bit: total 52 or 45. -/
def stock (ω : Bool × Bool) : Fin 2 → ℝ :=
  let small : ℝ := if ω.2 then 16 else 9
  if ω.1 then ![36, small] else ![small, 36]

def located (x : Bool) : Fin 2 → ℝ := if x then ![36, 16] else ![16, 36]

def terminal := volumes (cross 1 1) ![11, 11]

def Safe {X : Type} (L : Bool × Bool → X) : Set ℝ :=
  {s | 0 ≤ s ∧ Common L stock terminal s}

theorem location_envelope : Envelope Prod.fst stock located := by
  constructor
  · rintro ⟨x, y⟩ i
    cases x <;> cases y <;> fin_cases i <;> norm_num [stock, located]
  · intro x i
    exact ⟨(x, true), rfl, rfl⟩

theorem volume_envelope : Envelope Prod.snd stock (fun _ => ![36, 36]) := by
  constructor
  · rintro ⟨x, y⟩ i
    cases x <;> cases y <;> fin_cases i <;> norm_num [stock]
  · intro y i
    fin_cases i
    · exact ⟨(true, y), rfl, rfl⟩
    · exact ⟨(false, y), rfl, rfl⟩

theorem silent_envelope : Envelope (fun _ => ()) stock (fun _ => ![36, 36]) := by
  refine ⟨volume_envelope.1, ?_⟩
  intro _ i
  obtain ⟨ω, _, eq⟩ := volume_envelope.2 true i
  exact ⟨ω, rfl, eq⟩

theorem cell_max {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IsGreatest {s | Covers terminal ![p,r] s}
      (11*11 / (Real.sqrt p + Real.sqrt r)^2) := by
  have eq : {s | Covers terminal ![p,r] s} =
      {s | Network.feasible ![p,r] (cross 1 1) ![11,11] s} :=
    Set.ext fun s => covers_iff_feasible _ _ _ _
  rw [eq]
  simpa only [one_mul] using loop_max (A := 11) (B := 11) (h := 1) (k := 1)
    (by norm_num) (by norm_num) zero_lt_one zero_lt_one hp hr

theorem sqrt_stocks : Real.sqrt 36 = 6 ∧ Real.sqrt 16 = 4 := by
  constructor
  · rw [show (36 : ℝ) = 6^2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem unlocated_max {X : Type} [Nonempty X] {L : Bool × Bool → X}
    (env : Envelope L stock (fun _ => ![36,36])) :
    IsGreatest (Safe L) (121/144) := by
  apply common_max (limit := fun _ => 121/144) env
  · intro _ i
    fin_cases i <;> norm_num
  · intro _
    have c := cell_max (p := 36) (r := 36) (by norm_num) (by norm_num)
    norm_num [sqrt_stocks.1] at c
    exact c
  · exact ⟨⟨Classical.arbitrary X, rfl⟩, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  · norm_num

theorem located_max : IsGreatest (Safe Prod.fst) (121/100) := by
  apply common_max (limit := fun _ => 121/100) location_envelope
  · intro x i
    cases x <;> fin_cases i <;> norm_num [located]
  · intro x
    cases x
    · have c := cell_max (p := 16) (r := 36) (by norm_num) (by norm_num)
      norm_num [sqrt_stocks.1, sqrt_stocks.2] at c
      exact c
    · have c := cell_max (p := 36) (r := 16) (by norm_num) (by norm_num)
      norm_num [sqrt_stocks.1, sqrt_stocks.2] at c
      exact c
  · exact ⟨⟨true, rfl⟩, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  · norm_num

/-- The two signals have the same alphabet but different guaranteed charges.
All three claims are greatest-element statements over real-valued policies. -/
theorem gain_44 :
    IsGreatest (Safe (fun _ => ())) (121/144) ∧
    IsGreatest (Safe Prod.snd) (121/144) ∧
    IsGreatest (Safe Prod.fst) ((1 + 44/100)*(121/144)) := by
  rw [show (1 + 44/100)*(121/144 : ℝ) = 121/100 by norm_num]
  exact ⟨unlocated_max silent_envelope, unlocated_max volume_envelope, located_max⟩

theorem unit_charge :
    1 ∉ Safe (fun _ => ()) ∧ 1 ∉ Safe Prod.snd ∧ 1 ∈ Safe Prod.fst := by
  have lt : (121 : ℝ)/144 < 1 := by norm_num
  refine ⟨fun ok => lt.not_ge (gain_44.1.2 ok), fun ok => lt.not_ge (gain_44.2.1.2 ok),
    zero_le_one, ?_⟩
  apply (common_iff location_envelope terminal zero_le_one).mpr
  intro x
  obtain ⟨u, hu⟩ := (common_iff location_envelope terminal located_max.1.1).mp
    located_max.1.2 x
  refine ⟨u, fun i => le_trans ?_ (hu i)⟩
  have nn : 0 ≤ located x i := by cases x <;> fin_cases i <;> norm_num [located]
  exact mul_le_mul_of_nonneg_right (by norm_num) nn

end TST.V10.Signal
