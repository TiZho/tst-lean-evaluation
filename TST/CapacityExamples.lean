module

public import TST.CutProfiles
public import TST.CutRecovery
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.Capacity.Cases
open Finset

/-- An explicit routing at scale t and one matching cut certify the optimum. -/
private theorem peak_certificate {J I : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {p : I → Finset J} {c : I → ℝ} {d : J → ℝ} {t : ℝ} (A : Finset J)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (route : d ∈ feasible p (fun i => t * c i)) (pos : 0 < cut p c A)
    (tight : demand d A = t * cut p c A) :
    peak p c d = ENNReal.ofReal t := by
  apply le_antisymm ((peak_le_iff hc hd ht).mpr route)
  apply le_trans _ (le_iSup (ratio p c d) A)
  rw [ratio, ← ENNReal.ofReal_div_of_pos pos, tight, mul_div_cancel_right₀ _ pos.ne']

private theorem two_cases (A : Finset (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = univ := by
  revert A
  decide

namespace Split

def ports : Fin 3 → Finset (Fin 2) := ![{0}, {1}, univ]
def cap : Fin 3 → ℝ := ![3, 4, 2]
def left : Fin 3 → ℝ := ![1, 3/2, 1]
def right : Fin 3 → ℝ := ![2, 5/2, 1]
def six := Sum.elim ports ports
def rates := Sum.elim left right
def jobs : Fin 2 → ℝ := ![4, 5]
def flow : Fin 2 → Fin 3 → ℝ := ![![3, 0, 1], ![0, 4, 1]]

private theorem cap_nn : 0 ≤ cap := by
  intro i
  fin_cases i <;> norm_num [cap]

private theorem rates_nn : 0 ≤ rates := by
  rintro (i | i) <;> fin_cases i <;> norm_num [rates, left, right]

theorem weights :
    weight ports cap {0} = 3 ∧ weight ports cap {1} = 4 ∧ weight ports cap univ = 2 := by
  have a : (univ : Finset (Fin 2)) ≠ {0} := by decide
  have b : (univ : Finset (Fin 2)) ≠ {1} := by decide
  norm_num [weight, ports, cap, Fin.sum_univ_three, a, b, Ne.symm a, Ne.symm b]

theorem signature :
    cut ports cap {0} = 5 ∧ cut ports cap {1} = 6 ∧ cut ports cap univ = 9 := by
  norm_num [cut, cutOn, contribution, ports, cap, Fin.sum_univ_three]

/-- §30.1. The two three-resource pools together have the original cut function. -/
theorem split_cut : cut six rates = cut ports cap := by
  unfold six rates
  rw [parallel_cut]
  funext A
  simp only [Pi.add_apply, cut, cutOn, Fin.sum_univ_three, contribution]
  split_ifs <;> norm_num [left, right, cap]

theorem split_equivalence :
    weight six rates = weight ports cap ∧ feasible six rates = feasible ports cap ∧
      ∀ d, peak six rates d = peak ports cap d := by
  have same := (signature_complete rates_nn cap_nn).mpr split_cut
  exact ⟨signature_iff_weights.mp split_cut, same, peak_preserved rates_nn cap_nn same⟩

theorem allocation : Routing ports univ jobs flow ∧ load flow = cap := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num [flow]
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [flow, ports]
  · intro j
    fin_cases j <;> norm_num [flow, jobs, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [flow, cap, load, Fin.sum_univ_two]

/-- The first flexible unit serves type 0, the other serves type 1. -/
def splitFlow (j : Fin 2) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (![![1,0,1], ![0,3/2,0]] j) (![![2,0,0], ![0,5/2,1]] j)

theorem split_allocation : Routing six univ jobs splitFlow ∧ load splitFlow = rates := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro j (i | i) <;> fin_cases j <;> fin_cases i <;> norm_num [splitFlow]
  · rintro j (i | i) <;> fin_cases j <;> fin_cases i <;> simp [six, ports, splitFlow]
  · intro j
    rw [Fintype.sum_sum_type]
    fin_cases j <;> norm_num [splitFlow, jobs, Fin.sum_univ_three]
  · funext i
    rcases i with i | i <;> fin_cases i <;>
      norm_num [load, splitFlow, rates, left, right, Fin.sum_univ_two]

theorem unit_peak : peak ports cap jobs = 1 ∧ peak six rates jobs = 1 := by
  have hd : 0 ≤ jobs := by intro i; fin_cases i <;> norm_num [jobs]
  have fit : jobs ∈ feasible ports cap := ⟨flow, allocation.1, allocation.2.le⟩
  have eq : peak ports cap jobs = 1 := by
    refine le_antisymm ((nominal_iff cap_nn hd).mp fit) ?_
    apply le_trans _ (le_iSup (ratio ports cap jobs) univ)
    rw [ratio, signature.2.2, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 9)]
    norm_num [demand, jobs, Fin.sum_univ_two]
  exact ⟨eq, (split_equivalence.2.2 jobs).trans eq⟩

end Split

namespace Coalition

/-- §30.2. Only the first resource can serve the first two types. -/
def limited : Fin 2 → Finset (Fin 3) := ![{0,1}, {2}]
def five : Fin 2 → ℝ := fun _ => 5
def jobs : Fin 3 → ℝ := ![3,3,0]
def flow : Fin 3 → Fin 2 → ℝ := ![![3,0], ![3,0], ![0,0]]

private theorem jobs_nn : 0 ≤ jobs := by
  intro i
  fin_cases i <;> norm_num [jobs]

theorem margins :
    (∀ i, jobs i / cut limited five {i} ≤ 3/5) ∧
    demand jobs univ / cut limited five univ = 6/10 ∧
    demand jobs {0,1} = 6 ∧ cut limited five {0,1} = 5 := by
  have dis : ¬ (({0,1} : Finset (Fin 3)) ∩ {2}).Nonempty := by decide
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [jobs, cut, cutOn, contribution, limited, five, Fin.sum_univ_two]
  · norm_num [jobs, demand, cut, cutOn, contribution, limited, five, Fin.sum_univ_two,
      Fin.sum_univ_three]
  · norm_num [demand, jobs]
  · norm_num [cut, cutOn, contribution, limited, five, Fin.sum_univ_two, dis]

theorem overload :
    peak limited five jobs = ENNReal.ofReal (6/5) ∧ jobs ∉ feasible limited five := by
  obtain ⟨_, _, d, c⟩ := margins
  constructor
  · apply peak_certificate {0,1} (by intro i; norm_num [five]) jobs_nn (by norm_num)
    · refine ⟨flow, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j i
        fin_cases j <;> fin_cases i <;> norm_num [flow]
      · intro j i
        fin_cases j <;> fin_cases i <;> simp [flow, limited]
      · intro j
        fin_cases j <;> norm_num [flow, jobs, Fin.sum_univ_two]
      · intro i
        fin_cases i <;> norm_num [flow, load, five, Fin.sum_univ_three]
    · rw [c]; norm_num
    · rw [d, c]; norm_num
  · rintro ⟨f, route, cap⟩
    have le : demand jobs {0,1} ≤ cut limited five {0,1} := cuts_of_routing route cap _
    rw [d, c] at le
    norm_num at le

theorem flexible_peak :
    peak (fun _ : Fin 2 => univ) five jobs = ENNReal.ofReal (6/10) := by
  rw [full_access jobs_nn]
  have total : (∑ i, five i) = 10 := by norm_num [five, Fin.sum_univ_two]
  have volume : (∑ j, jobs j) = 6 := by norm_num [jobs, Fin.sum_univ_three]
  rw [total, volume, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 10)]

/-- Same singletons and total capacity, different intermediate cuts. -/
def pairs : Fin 3 → Finset (Fin 3) := ![{0,1}, {0,2}, {1,2}]
def mixed : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {2}, univ]
def units : Fin 3 → ℝ := fun _ => 1
def halves : Fin 4 → ℝ := ![1/2,1/2,1/2,3/2]
def request : Fin 3 → ℝ := ![7/5,7/5,0]
def witness : Fin 3 → Fin 3 → ℝ := ![![2/5,1,0], ![2/5,0,1], ![0,0,0]]

theorem matching_summaries :
    (∀ j, cut pairs units {j} = 2 ∧ cut mixed halves {j} = 2) ∧
    cut pairs units univ = 3 ∧ cut mixed halves univ = 3 ∧
    cut pairs units {0,1} = 3 ∧ cut mixed halves {0,1} = 5/2 := by
  have h₀ : (({0,1} : Finset (Fin 3)) ∩ {0,2}).Nonempty := by decide
  have h₁ : (({0,1} : Finset (Fin 3)) ∩ {1,2}).Nonempty := by decide
  have h₂ : ¬ (({0,1} : Finset (Fin 3)) ∩ {2}).Nonempty := by decide
  constructor
  · intro j
    fin_cases j <;> norm_num [cut, cutOn, contribution, pairs, mixed, units, halves,
      Fin.sum_univ_three, Fin.sum_univ_four]
  · simp only [cut, cutOn, Fin.sum_univ_three, Fin.sum_univ_four]
    norm_num [contribution, pairs, mixed, units, halves, h₀, h₁, h₂]

theorem separated :
    request ∈ feasible pairs units ∧ request ∉ feasible mixed halves := by
  constructor
  · refine ⟨witness, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j i
      fin_cases j <;> fin_cases i <;> norm_num [witness]
    · intro j i
      fin_cases j <;> fin_cases i <;> simp [witness, pairs]
    · intro j
      fin_cases j <;> norm_num [witness, request, Fin.sum_univ_three]
    · intro i
      fin_cases i <;> norm_num [load, units, witness, Fin.sum_univ_three]
  · rintro ⟨f, route, cap⟩
    have le : demand request {0,1} ≤ cut mixed halves {0,1} := cuts_of_routing route cap _
    rw [matching_summaries.2.2.2.2] at le
    norm_num [demand, request] at le

end Coalition

namespace Drain
open Recovery

def separate (i : Fin 2) : Finset (Fin 2) := {i}
def shared (_ : Fin 1) : Finset (Fin 2) := univ
def initial : Fin 2 → ℝ := fun _ => 3
def influx (a : ℝ) : Fin 2 → ℝ := fun _ => a

/-- Time and attainment with stock guards equal to the initial stocks. -/
def Optimal {I : Type*} [Fintype I] (p : I → Finset (Fin 2)) (a t : ℝ) : Prop :=
  time p (fun _ => 1) (influx a) initial = t ∧
  IsLeast {T | ∃ r, Hits p (fun _ => 1) (influx a) initial initial r T} t

theorem initial_nn : 0 ≤ initial := by intro i; norm_num [initial]

private theorem certify {I : Type*} [Fintype I] (p : I → Finset (Fin 2))
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (check : ∀ A : Finset (Fin 2), A.Nonempty →
      demand (influx a) A < cut p (fun _ => 1) A ∧
      demand initial A + t * demand (influx a) A ≤ t * cut p (fun _ => 1) A)
    (tight : delay p (fun _ => 1) (influx a) initial univ = t) :
    Optimal p a t := by
  have stable : Stable p (fun _ => 1) (influx a) := fun A h => (check A h).1
  have eq : time p (fun _ => 1) (influx a) initial = t := by
    refine le_antisymm ((time_le_iff stable ht).mpr ?_) (tight.ge.trans (delay_le _ _ _ _ _))
    intro A
    by_cases ne : A.Nonempty
    · exact (check A ne).2
    · simp [not_nonempty_iff_eq_empty.mp ne, demand, cut]
  refine ⟨eq, ?_⟩
  rw [← eq]
  exact (Recovery.min_max (fun _ => zero_le_one) (fun _ => ha) initial_nn le_rfl stable).1

private theorem all_cuts (P : Finset (Fin 2) → Prop) :
    (∀ A : Finset (Fin 2), A.Nonempty → P A) ↔ P {0} ∧ P {1} ∧ P univ := by
  constructor
  · intro h
    exact ⟨h _ (singleton_nonempty _), h _ (singleton_nonempty _), h _ univ_nonempty⟩
  · rintro ⟨h₀, h₁, h₂⟩ A ne
    rcases two_cases A with rfl | rfl | rfl | rfl
    · exact (not_nonempty_empty ne).elim
    · exact h₀
    · exact h₁
    · exact h₂

theorem no_arrivals : Optimal separate 0 3 ∧ Optimal shared 0 6 := by
  constructor <;> apply certify _ (by norm_num) (by norm_num) <;>
    simp only [all_cuts, delay, cut, cutOn, Fin.sum_univ_two] <;>
    norm_num [initial, influx, demand, contribution, separate, shared, Fin.sum_univ_two]

theorem with_arrivals : Optimal separate (1/5) (15/4) ∧ Optimal shared (1/5) 10 := by
  constructor <;> apply certify _ (by norm_num) (by norm_num) <;>
    simp only [all_cuts, delay, cut, cutOn, Fin.sum_univ_two] <;>
    norm_num [initial, influx, demand, contribution, separate, shared, Fin.sum_univ_two]

/-- §30.3. Each window is active with zero input and three resolved units. -/
theorem zero_alpha (j : Fin 2) :
    let ha : 0 ≤ influx 0 := fun _ => le_rfl
    (account ha initial_nn (time_nonneg separate (fun _ => 1) (influx 0) initial) j).ratio =
      .finite 0 ∧
    (account ha initial_nn (time_nonneg shared (fun _ => 1) (influx 0) initial) j).ratio =
      .finite 0 := by
  intro ha
  constructor <;> rw [account_alpha] <;> norm_num [initial, influx]

end Drain
end TST.Capacity.Cases
