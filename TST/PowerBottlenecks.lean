module

public import TST.PowerZeros
public import TST.PeakSensitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset Filter Topology Capacity

variable {ι J I : Type*}

theorem powers_pos (s : Finset ι) (ne : s.Nonempty) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (e : ι → ℝ) {x : ℝ} (hx : 0 < x) :
    0 < powers s v e x :=
  sum_pos (fun i _ => mul_pos (hv i) (Real.rpow_pos_of_pos hx _)) ne

theorem powers_continuous (s : Finset ι) (v e : ι → ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (powers s v e) x := by
  exact tendsto_finsetSum (f := fun i y => v i * y ^ e i) s fun i _ =>
    tendsto_const_nhds.mul (Real.continuousAt_rpow_const x (e i) (.inl hx.ne'))

/-- Derivative with respect to the logarithm of the scale. -/
theorem powers_log_deriv (s : Finset ι) (v e : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun t => powers s v e (Real.exp t))
      (powers s (fun i => e i * v i) e (Real.exp u)) u := by
  unfold powers
  simp_rw [← Real.exp_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((Real.hasDerivAt_exp (u * e i)).comp u
    ((hasDerivAt_id' u).mul_const (e i))).const_mul (v i)
  simpa only [Function.comp_def, one_mul, mul_assoc, mul_comm, mul_left_comm] using h

/-- A fixed graph with positive coefficients and arbitrary real exponents. -/
structure Network (J I : Type*) where
  ports : I → Finset J
  d : J → ℝ
  c : I → ℝ
  a : J → ℝ
  b : I → ℝ
  demand_pos : ∀ j, 0 < d j
  capacity_pos : ∀ i, 0 < c i
  served : ∀ j, ∃ i, j ∈ ports i

variable [DecidableEq J] [Fintype I] (G : Network J I)

def neighbors (A : Branch J) : Finset I :=
  univ.filter fun i => (A.val ∩ G.ports i).Nonempty

theorem has_neighbor (A : Branch J) : (neighbors G A).Nonempty := by
  obtain ⟨j, hj⟩ := A.property
  obtain ⟨i, hi⟩ := G.served j
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, j, mem_inter.mpr ⟨hj, hi⟩⟩⟩

def branchRatio (A : Branch J) (x : ℝ) :=
  powers A.val G.d G.a x / powers (neighbors G A) G.c G.b x

def requests (x : ℝ) (j : J) := G.d j * x ^ G.a j

def resources (x : ℝ) (i : I) := G.c i * x ^ G.b i

theorem ratio_eq (A : Branch J) (x : ℝ) :
    branchRatio G A x = loadRatio G.ports (resources G x) (requests G x) A := by
  simp only [branchRatio, powers, neighbors, sum_filter, loadRatio, demand, cut, cutOn,
    contribution, requests, resources]

theorem branch_continuous (A : Branch J) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (branchRatio G A) x :=
  (powers_continuous _ _ _ hx).div (powers_continuous _ _ _ hx)
    (powers_pos _ (has_neighbor G A) G.capacity_pos G.b hx).ne'

def elasticity (A : Branch J) (x : ℝ) :=
  powers A.val (fun j => G.a j * G.d j) G.a x / powers A.val G.d G.a x -
  powers (neighbors G A) (fun i => G.b i * G.c i) G.b x / powers (neighbors G A) G.c G.b x

theorem branch_elasticity (A : Branch J) (u : ℝ) :
    HasDerivAt (fun t => Real.log (branchRatio G A (Real.exp t)))
      (elasticity G A (Real.exp u)) u := by
  have num (t : ℝ) := powers_pos _ A.property G.demand_pos G.a (Real.exp_pos t)
  have den (t : ℝ) := powers_pos _ (has_neighbor G A) G.capacity_pos G.b (Real.exp_pos t)
  have h := ((powers_log_deriv _ G.d G.a u).log (num u).ne').sub
    ((powers_log_deriv _ G.c G.b u).log (den u).ne')
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => Real.log_div (num t).ne' (den t).ne'

variable [Fintype J] [Nonempty J]

def charge (x : ℝ) := highest (fun A => branchRatio G A x)

theorem charge_continuous {x : ℝ} (hx : 0 < x) : ContinuousAt (charge G) x :=
  ContinuousAt.finset_sup'_apply (f := branchRatio G) univ_nonempty
    (fun A _ => branch_continuous G A hx)

theorem charge_eq (x : ℝ) :
    charge G x = realPeak G.ports (resources G x) (requests G x) := by
  simp only [charge, ratio_eq, realPeak]

theorem routing_peak {x : ℝ} (hx : 0 < x) :
    peak G.ports (resources G x) (requests G x) = ENNReal.ofReal (charge G x) := by
  rw [charge_eq]
  exact peak_eq (Critical.covered (fun i =>
    mul_pos (G.capacity_pos i) (Real.rpow_pos_of_pos hx _)) G.served) _

theorem scale_feasible {x : ℝ} (hx : 0 < x) :
    requests G x ∈ feasible G.ports (resources G x) ↔ charge G x ≤ 1 := by
  rw [charge_eq]
  have hc : ∀ i, 0 < resources G x i :=
    fun i => mul_pos (G.capacity_pos i) (Real.rpow_pos_of_pos hx _)
  exact feasible_peak (fun i => (hc i).le)
    (fun j => (mul_pos (G.demand_pos j) (Real.rpow_pos_of_pos hx _)).le)
    (Critical.covered hc G.served)

theorem unique_elasticity (A : Branch J) (u : ℝ)
    (only : active (fun B => branchRatio G B (Real.exp u)) = {A}) :
    HasDerivAt (fun t => Real.log (charge G (Real.exp t))) (elasticity G A (Real.exp u)) u := by
  apply (branch_elasticity G A u).congr_of_eventuallyEq
  have near := local_maximum (fun B => branch_continuous G B (Real.exp_pos u))
  filter_upwards [(Real.continuous_exp.tendsto u).eventually near] with t eq
  have val : charge G (Real.exp t) = branchRatio G A (Real.exp t) := by
    refine eq.trans ?_
    apply sup'_eq_of_forall
    intro B mem
    rw [only, mem_singleton] at mem
    rw [mem]
  rw [val]

end TST.Bottleneck
