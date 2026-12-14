module

public import TST.PeakSensitivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace TST.Interaction
open Finset Capacity Capacity.Critical Bottleneck

variable {J I : Type*} [Fintype J] {d a : J → ℝ} {M t ρ b : ℝ}

/-- The common channel charges each unit independently of local routing. -/
def sharedWork (a d : J → ℝ) := ∑ j, a j * d j

theorem shared_scale (a d : J → ℝ) (ρ : ℝ) : sharedWork a (scaled ρ d) = ρ * sharedWork a d := by
  unfold sharedWork
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq J] [Nonempty J] [Fintype I] {p : I → Finset J} {c : I → ℝ}

theorem peak_nonneg (cov : Covered p c) (hd : 0 ≤ d) : 0 ≤ realPeak p c d := by
  obtain ⟨A⟩ := (inferInstance : Nonempty (Branch J))
  exact (div_nonneg (demand_nn hd A.val) (cov _ A.property).le).trans
    (le_highest (loadRatio p c d) A)

theorem peak_budget (hc : 0 ≤ c) (cov : Covered p c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    d ∈ feasible p (scaled t c) ↔ realPeak p c d ≤ t := by
  change d ∈ feasible p (fun i => t * c i) ↔ _
  rw [← peak_le_iff hc hd ht, Bottleneck.peak_eq cov, ENNReal.ofReal_le_ofReal_iff ht]

def jointPeak (p : I → Finset J) (c : I → ℝ) (a : J → ℝ) (M : ℝ) (d : J → ℝ) :=
  max (realPeak p c d) (sharedWork a d / M)

def jointFeasible (p : I → Finset J) (c : I → ℝ) (a : J → ℝ) (M : ℝ) (d : J → ℝ) :=
  d ∈ feasible p c ∧ sharedWork a d ≤ M

theorem joint_iff (hc : 0 ≤ c) (cov : Covered p c) (hd : 0 ≤ d) (hM : 0 < M) (ht : 0 ≤ t) :
    jointFeasible p (scaled t c) a (t * M) d ↔ jointPeak p c a M d ≤ t := by
  rw [jointFeasible, jointPeak, peak_budget hc cov hd ht, max_le_iff, div_le_iff₀ hM]

/-- 35.5. Simultaneous fluid service with a shared resource. The minimum
is attained even if the required multiplier exceeds nominal capacity. -/
theorem joint_minimum (hc : 0 ≤ c) (cov : Covered p c) (hd : 0 ≤ d)
    (a : J → ℝ) (hM : 0 < M) :
    IsLeast {t | 0 ≤ t ∧ jointFeasible p (scaled t c) a (t * M) d} (jointPeak p c a M d) := by
  have nn : 0 ≤ jointPeak p c a M d := (peak_nonneg cov hd).trans (le_max_left _ _)
  exact ⟨⟨nn, (joint_iff hc cov hd hM nn).mpr le_rfl⟩,
    fun _ h => (joint_iff hc cov hd hM h.1).mp h.2⟩

omit [Fintype J] [Nonempty J] in
theorem scaled_covered (cov : Covered p c) (hr : 0 < ρ) : Covered p (scaled ρ c) := by
  intro A ne
  change 0 < cut p (fun i => ρ * c i) A
  rw [cut_scale]
  exact mul_pos hr (cov _ ne)

theorem local_peak_scale (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) (hr : 0 < ρ) :
    realPeak p (scaled ρ c) (scaled ρ d) = realPeak p c d := by
  unfold realPeak
  congr 1
  funext A
  rw [loadRatio, loadRatio, demand_scale]
  change ρ * demand d A.val / cut p (fun i => ρ * c i) A.val = _
  rw [cut_scale, mul_div_mul_left _ _ hr.ne']

theorem joint_scale (p : I → Finset J) (c : I → ℝ) (a d : J → ℝ) (M b : ℝ) (hr : 0 < ρ) :
    jointPeak p (scaled ρ c) a (ρ ^ b * M) (scaled ρ d) =
      max (realPeak p c d) (ρ ^ (1 - b) * (sharedWork a d / M)) := by
  rw [jointPeak, local_peak_scale _ _ _ hr, shared_scale, Real.rpow_sub hr,
    Real.rpow_one, div_mul_div_comm]

theorem replication_ceiling (hc : 0 ≤ c) (cov : Covered p c) (hd : 0 ≤ d)
    (hM : 0 < M) (hr : 0 < ρ) (work : 0 < sharedWork a d) (sublinear : b < 1)
    (localFit : realPeak p c d ≤ 1) :
    jointFeasible p (scaled ρ c) a (ρ ^ b * M) (scaled ρ d) ↔
      ρ ≤ (M / sharedWork a d) ^ (1 / (1 - b)) := by
  have test := joint_iff (a := a) (scaled_nonneg hc hr.le) (scaled_covered cov hr)
    (scaled_nonneg hd hr.le) (mul_pos (Real.rpow_pos_of_pos hr b) hM) zero_le_one
  have unit : scaled 1 (scaled ρ c) = scaled ρ c := by funext i; simp [scaled]
  rw [unit, one_mul] at test
  rw [test, joint_scale _ _ _ _ _ _ hr, max_le_iff, and_iff_right localFit, one_div,
    Real.le_rpow_inv_iff_of_pos hr.le (div_pos hM work).le (sub_pos.mpr sublinear),
    ← mul_div_assoc, div_le_iff₀ hM, one_mul, le_div_iff₀ work]

end TST.Interaction
