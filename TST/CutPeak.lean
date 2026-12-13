module

public import TST.CutCapacity
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.Capacity
open Finset
open scoped ENNReal

variable {J I : Type*} [DecidableEq J] [Fintype J] [Fintype I]

/-- Extended ratios omit 0/0 by giving it the neutral value for suprema.
Positive demand divided by zero gives infinity. -/
def ratio (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) (A : Finset J) :=
  ENNReal.ofReal (demand d A) / ENNReal.ofReal (cut p c A)

def peak (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) := ⨆ A, ratio p c d A

def congestion (c : I → ℝ) (f : J → I → ℝ) :=
  ⨆ i, ENNReal.ofReal (load f i / c i)

variable {p : I → Finset J} {c : I → ℝ} {d : J → ℝ} {t : ℝ}

omit [Fintype J] in
theorem cut_scale (p : I → Finset J) (c : I → ℝ) (t : ℝ) (A : Finset J) :
    cut p (fun i => t * c i) A = t * cut p c A := by
  unfold cut cutOn
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold contribution
  split <;> simp

omit [Fintype J] in
theorem ratio_le (hc : 0 ≤ c) (ht : 0 ≤ t) (A : Finset J) :
    ratio p c d A ≤ ENNReal.ofReal t ↔ demand d A ≤ t * cut p c A := by
  unfold ratio
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ht, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht (show 0 ≤ cut p c A from cut_nonneg hc p univ A))]

theorem peak_le_iff (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    peak p c d ≤ ENNReal.ofReal t ↔ d ∈ feasible p (fun i => t * c i) := by
  rw [feasible_iff (show 0 ≤ fun i => t * c i from fun i => mul_nonneg ht (hc i)) hd]
  simp only [peak, iSup_le_iff, ratio_le hc ht, cut_scale]

theorem nominal_iff (hc : 0 ≤ c) (hd : 0 ≤ d) : d ∈ feasible p c ↔ peak p c d ≤ 1 := by
  simpa using (peak_le_iff (p := p) hc hd (show (0:ℝ) ≤ 1 by exact zero_le_one)).symm

/-- A nonempty cut attains the supremum whenever there is at least one type. -/
theorem worst_cut [Nonempty J] (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) :
    ∃ A : Finset J, A.Nonempty ∧ ratio p c d A = peak p c d := by
  obtain ⟨A, h⟩ := Finite.ciSup_mem (ratio p c d)
  by_cases ne : A.Nonempty
  · exact ⟨A, ne, h⟩
  rw [not_nonempty_iff_eq_empty.mp ne] at h
  refine ⟨univ, univ_nonempty, le_antisymm (le_iSup _ _) ?_⟩
  change (⨆ B, ratio p c d B) ≤ _
  rw [← h]
  simp [ratio, demand]

theorem infinite_iff (hc : 0 ≤ c) :
    peak p c d = ∞ ↔ ∃ A, 0 < demand d A ∧ cut p c A = 0 := by
  constructor
  · intro h
    obtain ⟨A, ha⟩ := Finite.ciSup_mem (ratio p c d)
    have top := ha.trans h
    rw [ratio, ENNReal.div_eq_top] at top
    rcases top with ⟨pos, zero⟩ | ⟨bad, _⟩
    · exact ⟨A, ENNReal.ofReal_ne_zero_iff.mp pos,
        le_antisymm (ENNReal.ofReal_eq_zero.mp zero) (cut_nonneg hc p univ A)⟩
    · exact (ENNReal.ofReal_ne_top bad).elim
  · rintro ⟨A, pos, zero⟩
    apply top_unique
    refine le_iSup_of_le A ?_
    rw [ratio, zero, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr pos)]

omit [Fintype I] [DecidableEq J] in
theorem congestion_le (hc : ∀ i, 0 < c i) (f : J → I → ℝ) (ht : 0 ≤ t) :
    congestion c f ≤ ENNReal.ofReal t ↔ load f ≤ fun i => t * c i := by
  simp only [congestion, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff ht, div_le_iff₀ (hc _)]
  rfl

omit [DecidableEq J] in
theorem congestion_finite (c : I → ℝ) (f : J → I → ℝ) : congestion c f ≠ ∞ :=
  iSup_ne_top fun _ => ENNReal.ofReal_ne_top

/-- No capacity bound is imposed on the routing being compared. -/
theorem peak_lower (hc : ∀ i, 0 < c i) {f : J → I → ℝ} (route : Routing p univ d f) :
    peak p c d ≤ congestion c f := by
  have hd : 0 ≤ d := feasible_nonneg (p := p) (c := load f) ⟨f, route, le_rfl⟩
  have eq := ENNReal.ofReal_toReal (congestion_finite c f)
  have ht := ENNReal.toReal_nonneg (a := congestion c f)
  refine le_trans ((peak_le_iff (p := p) (fun i => (hc i).le) hd ht).mpr ?_) eq.le
  exact ⟨f, route, (congestion_le hc f ht).mp eq.ge⟩

/-- Theorem 28.1. A finite cut bound is achieved even in overload. -/
theorem optimal_routing (hc : ∀ i, 0 < c i) (hd : 0 ≤ d) (finite : peak p c d ≠ ∞) :
    ∃ f, Routing p univ d f ∧ congestion c f = peak p c d := by
  have eq := ENNReal.ofReal_toReal finite
  have ht := ENNReal.toReal_nonneg (a := peak p c d)
  obtain ⟨f, route, cap⟩ :=
    (peak_le_iff (p := p) (show 0 ≤ c from fun i => (hc i).le) hd ht).mp eq.ge
  exact ⟨f, route, le_antisymm (((congestion_le hc f ht).mpr cap).trans_eq eq)
    (peak_lower hc route)⟩

theorem no_routing_iff (hc : ∀ i, 0 < c i) (hd : 0 ≤ d) :
    (¬ ∃ f, Routing p univ d f) ↔ peak p c d = ∞ := by
  constructor
  · intro h
    by_contra finite
    obtain ⟨f, r, _⟩ := optimal_routing hc hd finite
    exact h ⟨f, r⟩
  · rintro top ⟨f, r⟩
    exact congestion_finite c f (top_unique (top ▸ peak_lower hc r))

/-- Theorem 28.2, preservation of the peak including infeasible isolated types. -/
theorem peak_preserved {K : Type*} [Fintype K] {q : K → Finset J} {b : K → ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (same : feasible p c = feasible q b) (d : J → ℝ) :
    peak p c d = peak q b d := by
  unfold peak ratio
  rw [(signature_complete hc hb).mp same]

/-- Only types with strictly positive demand require a neighbor. -/
theorem finite_iff_served (hc : ∀ i, 0 < c i) :
    peak p c d ≠ ∞ ↔ ∀ j, 0 < d j → ∃ i, j ∈ p i := by
  constructor
  · intro finite j hj
    by_contra! isolated
    apply finite
    apply (infinite_iff (show 0 ≤ c from fun i => (hc i).le)).mpr
    refine ⟨{j}, by simpa [demand] using hj, ?_⟩
    apply sum_eq_zero
    intro i _
    have empty : ¬ ({j} ∩ p i).Nonempty := by
      rintro ⟨k, hk⟩
      have e : k = j := mem_singleton.mp (mem_inter.mp hk).1
      exact isolated i (e ▸ (mem_inter.mp hk).2)
    exact ite_eq_right empty
  · intro serve top
    obtain ⟨A, pos, zero⟩ := (infinite_iff (show 0 ≤ c from fun i => (hc i).le)).mp top
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ A, 0 < d j := by
      by_contra! h
      exact pos.not_ge (sum_nonpos h)
    obtain ⟨i, hi⟩ := serve j hj'
    have h : c i ≤ cut p c A := by
      have eq : contribution (p i) (c i) A = c i :=
        ite_eq_left (show (A ∩ p i).Nonempty from ⟨j, mem_inter.mpr ⟨hj, hi⟩⟩)
      refine eq.ge.trans (single_le_sum (f := fun k => contribution (p k) (c k) A)
        (fun k _ => ?_) (mem_univ i))
      unfold contribution
      split <;> first | exact (hc k).le | exact le_rfl
    exact (hc i).not_ge (h.trans_eq zero)

/-- The minimum over all routings and maximum over nonempty cuts are
both attained. The capacities are denominators, not feasibility constraints. -/
theorem min_max [Nonempty J] (hc : ∀ i, 0 < c i) (hd : 0 ≤ d)
    (cover : ∀ j, ∃ i, j ∈ p i) :
    IsLeast {r | ∃ f, Routing p univ d f ∧ congestion c f = r} (peak p c d) ∧
    IsGreatest ((ratio p c d) '' {A | A.Nonempty}) (peak p c d) := by
  have finite := (finite_iff_served (p := p) (d := d) hc).mpr fun j _ => cover j
  refine ⟨⟨optimal_routing hc hd finite, ?_⟩, ⟨worst_cut p c d, ?_⟩⟩
  · rintro _ ⟨f, route, rfl⟩
    exact peak_lower hc route
  · rintro _ ⟨A, _, rfl⟩
    exact le_iSup (ratio p c d) A

theorem adding_edges {q : I → Finset J} (hc : ∀ i, 0 < c i) (hd : 0 ≤ d)
    (more : ∀ i, p i ⊆ q i) : peak q c d ≤ peak p c d := by
  by_cases top : peak p c d = ∞
  · rw [top]
    exact le_top
  obtain ⟨f, route, eq⟩ := optimal_routing hc hd top
  rw [← eq]
  exact peak_lower hc ⟨route.nonneg,
    fun j i h => route.support j i (fun e => h (more i e)), route.volume⟩

theorem full_access [Nonempty J] (hd : 0 ≤ d) (c : I → ℝ) :
    peak (fun _ : I => univ) c d =
      ENNReal.ofReal (∑ j, d j) / ENNReal.ofReal (∑ i, c i) := by
  let all : I → Finset J := fun _ => univ
  have cap (A : Finset J) (ne : A.Nonempty) : cut all c A = ∑ i, c i := by
    simp [cut, cutOn, contribution, all, ne]
  obtain ⟨A, ne, eq⟩ := worst_cut all c d
  change peak all c d = _
  apply le_antisymm
  · rw [← eq, ratio, cap A ne]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _ => hd j))) _
  · refine le_trans ?_ (le_iSup (ratio all c d) univ)
    rw [ratio, cap univ univ_nonempty]
    exact le_rfl

omit [DecidableEq J] in
/-- The supremum is attained by a resource with maximal normalized load. -/
theorem congestion_max [Nonempty I] (c : I → ℝ)
    (f : J → I → ℝ) :
    ∃ i, congestion c f = ENNReal.ofReal (load f i / c i) ∧
      ∀ k, load f k / c k ≤ load f i / c i := by
  obtain ⟨i, _, best⟩ := univ.exists_max_image (fun k => load f k / c k) univ_nonempty
  have high (k) := best k (mem_univ k)
  exact ⟨i, le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal (high k))
    (le_iSup (fun k => ENNReal.ofReal (load f k / c k)) i), high⟩

namespace Example

/-- Two types share the unit resource and cannot use the spare capacity of the third. -/
def profile (i : Bool) : Finset (Fin 3) := if i then {2} else {0, 1}
def capacity (i : Bool) : ℝ := if i then 3 else 1
def work (j : Fin 3) : ℝ := if j = 2 then 1/2 else 3/4

theorem collective_obstruction :
    (∀ j, work j ≤ cut profile capacity {j}) ∧
    demand work univ = 2 ∧ cut profile capacity univ = 4 ∧
    demand work {0, 1} = 3/2 ∧ cut profile capacity {0, 1} = 1 ∧
    work ∉ feasible profile capacity := by
  have cut_pair : cut profile capacity {0, 1} = 1 := by
    unfold cut cutOn
    rw [Fintype.sum_bool]
    norm_num [contribution, profile, capacity, show ¬ (({0,1} : Finset (Fin 3)) ∩ {2}).Nonempty by decide]
  have work_pair : demand work {0, 1} = 3/2 := by norm_num [demand, work]
  refine ⟨fun j => ?_, ?_, ?_, work_pair, cut_pair, ?_⟩
  · fin_cases j <;> norm_num [cut, cutOn, Fintype.sum_bool, contribution, profile, capacity, work]
  · norm_num [demand, work, Fin.sum_univ_succ]
  · norm_num [cut, cutOn, Fintype.sum_bool, contribution, profile, capacity]
  · rintro ⟨f, route, cap⟩
    have h : demand work {0, 1} ≤ cut profile capacity {0, 1} := cuts_of_routing route cap _
    linarith

theorem collective_peak : peak profile capacity work = ENNReal.ofReal (3/2) := by
  have hc : 0 ≤ capacity := by intro i; cases i <;> norm_num [capacity]
  have hd : 0 ≤ work := by intro j; change 0 ≤ work j; unfold work; split <;> norm_num
  have pair : ratio profile capacity work {0, 1} = ENNReal.ofReal (3/2) := by
    rw [ratio, collective_obstruction.2.2.2.1, collective_obstruction.2.2.2.2.1]
    simp
  refine le_antisymm ((peak_le_iff hc hd (by norm_num : (0:ℝ) ≤ 3/2)).mpr ?_)
    (pair.ge.trans (le_iSup (ratio profile capacity work) {0, 1}))
  let f (j : Fin 3) (i : Bool) := if j ∈ profile i then work j else 0
  refine ⟨f, ⟨fun j i => ?_, fun j i h => by simp [f, h], fun j => ?_⟩, fun i => ?_⟩
  · unfold f
    split <;> first | exact hd j | exact le_rfl
  · fin_cases j <;> norm_num [f, profile, Fintype.sum_bool]
  · cases i <;> norm_num [f, load, Fin.sum_univ_succ, work, profile, capacity]

end Example
end TST.Capacity
