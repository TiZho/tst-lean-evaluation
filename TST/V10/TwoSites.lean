module

public import TST.V10.Rupture
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Network

def stocks : Fin 2 → ℝ := ![36, 16]
def feedback (i j : Fin 2) : ℝ := if i = j then 0 else 1

/-- Note 02A, p. 6. With the initial capacities, 72% of the stock is recoverable. -/
theorem initial :
    IsGreatest {s | feasible stocks feedback ![12, 6] s} (72 / 100) := by
  apply charge_max (w := ![1, 2]) (v := ![18/5, 24/5])
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [stocks]
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num [stocks, feedback, Fin.sum_univ_two]
  · funext i; fin_cases i <;> norm_num [cost, stocks, feedback, Fin.sum_univ_two]

/-- Same total capacity. The threshold rises by one eighth relative to the old one.
Both configurations are still insufficient for the full stock. -/
theorem balanced :
    IsGreatest {s | feasible stocks feedback ![9, 9] s} ((1 + 1/8) * (72 / 100)) := by
  apply charge_max (w := ![1, 1]) (v := ![27/5, 18/5])
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [stocks]
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num [stocks, feedback, Fin.sum_univ_two]
  · funext i; fin_cases i <;> norm_num [cost, stocks, feedback, Fin.sum_univ_two]

end TST.V10.TwoSites
