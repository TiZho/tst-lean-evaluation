module

public import TST.PowerBottlenecks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset Filter Topology Capacity

variable {ι J I : Type*}

def leadingMass (s : Finset ι) (ne : s.Nonempty) (v e : ι → ℝ) :=
  ∑ i ∈ s, if e i = s.sup' ne e then v i else 0

theorem leading_pos (s : Finset ι) (ne : s.Nonempty) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (e : ι → ℝ) : 0 < leadingMass s ne v e := by
  obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup' ne e
  apply sum_pos'
  · intro j _
    split
    · exact (hv j).le
    · exact le_rfl
  · exact ⟨i, hi, by rw [ite_eq_left eq.symm]; exact hv i⟩

private theorem lower_power {a b : ℝ} (lt : a < b) :
    Tendsto (fun x : ℝ => x ^ (a - b)) atTop (𝓝 0) := by
  simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr lt)

theorem powers_limit (s : Finset ι) (ne : s.Nonempty) (v e : ι → ℝ) :
    Tendsto (fun x : ℝ => powers s v e x / x ^ s.sup' ne e)
      atTop (𝓝 (leadingMass s ne v e)) := by
  let m := s.sup' ne e
  have term (i : ι) (hi : i ∈ s) :
      Tendsto (fun x : ℝ => v i * x ^ (e i - m)) atTop
        (𝓝 (if e i = m then v i else 0)) := by
    rcases (le_sup' e hi : e i ≤ m).eq_or_lt with eq | lt
    · simp [eq, m]
    · rw [ite_eq_right lt.ne]
      simpa using (lower_power lt).const_mul (v i)
  apply (tendsto_finsetSum s term).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [powers, sum_div, Real.rpow_sub hx, mul_div_assoc, m]

variable [DecidableEq J] [Fintype I] (G : Network J I)

def exponent (A : Branch J) :=
  A.val.sup' A.property G.a - (neighbors G A).sup' (has_neighbor G A) G.b

def coefficient (A : Branch J) :=
  leadingMass A.val A.property G.d G.a /
  leadingMass (neighbors G A) (has_neighbor G A) G.c G.b

theorem coefficient_pos (A : Branch J) : 0 < coefficient G A :=
  div_pos (leading_pos _ _ G.demand_pos _) (leading_pos _ _ G.capacity_pos _)

theorem branch_limit (A : Branch J) :
    Tendsto (fun x : ℝ => branchRatio G A x / x ^ exponent G A)
      atTop (𝓝 (coefficient G A)) := by
  have num := powers_limit _ A.property G.d G.a
  have den := powers_limit _ (has_neighbor G A) G.c G.b
  apply (num.div den (leading_pos _ _ G.capacity_pos G.b).ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [branchRatio, exponent, Real.rpow_sub hx]
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

variable [Fintype J] [Nonempty J]

def dominant := highest (exponent G)

def amplitude := (active (exponent G)).sup' (has_active _) (coefficient G)

theorem amplitude_pos : 0 < amplitude G := by
  obtain ⟨A, mem⟩ := has_active (exponent G)
  exact (coefficient_pos G A).trans_le (le_sup' (coefficient G) mem)

theorem scaled_branch_limit (A : Branch J) :
    Tendsto (fun x : ℝ => branchRatio G A x / x ^ dominant G)
      atTop (𝓝 (if exponent G A = dominant G then coefficient G A else 0)) := by
  rcases (le_highest (exponent G) A : exponent G A ≤ dominant G).eq_or_lt with eq | lt
  · change exponent G A = dominant G at eq
    rw [ite_eq_left eq, ← eq]
    exact branch_limit G A
  · change exponent G A < dominant G at lt
    rw [ite_eq_right lt.ne]
    have lim := (branch_limit G A).mul (lower_power lt)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_sub hx]
    have h := Real.rpow_pos_of_pos hx (exponent G A)
    field_simp

private theorem amplitude_eq :
    amplitude G = highest (fun A => if exponent G A = dominant G then coefficient G A else 0) := by
  let f (A : Branch J) := if exponent G A = dominant G then coefficient G A else 0
  apply le_antisymm
  · apply (sup'_le_iff (has_active _) _).mpr
    intro A mem
    have eq : exponent G A = dominant G := (mem_filter.mp mem).2
    exact (ite_eq_left eq : f A = coefficient G A).symm.le.trans (le_highest f A)
  · apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    split
    next eq => exact le_sup' (coefficient G) (mem_filter.mpr ⟨mem_univ A, eq⟩)
    next => exact (amplitude_pos G).le

/-- 34.1. All leading terms of a tied exponent contribute to each cut.
Only cuts of maximal exponent survive the common normalization. -/
theorem dominant_limit :
    Tendsto (fun x : ℝ => charge G x / x ^ dominant G) atTop (𝓝 (amplitude G)) := by
  rw [amplitude_eq]
  have lim := Tendsto.finset_sup'_nhds_apply (s := univ)
    (f := fun A x => branchRatio G A x / x ^ dominant G)
    (g := fun A => if exponent G A = dominant G then coefficient G A else 0)
    univ_nonempty (fun A _ => scaled_branch_limit G A)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have mono : Monotone (fun y : ℝ => y / x ^ dominant G) :=
    fun _ _ le => div_le_div_of_nonneg_right le (Real.rpow_pos_of_pos hx _).le
  exact (apply_sup'_eq_sup'_comp univ_nonempty (f := fun A => branchRatio G A x)
    (fun y => y / x ^ dominant G) (fun u v => mono.map_max)).symm

theorem leading_equivalent :
    Tendsto (fun x : ℝ => charge G x / (amplitude G * x ^ dominant G)) atTop (𝓝 1) := by
  have lim := (dominant_limit G).div_const (amplitude G)
  rw [div_self (amplitude_pos G).ne'] at lim
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc] using lim


theorem falling (neg : dominant G < 0) : Tendsto (charge G) atTop (𝓝 0) := by
  have pow : Tendsto (fun x : ℝ => x ^ dominant G) atTop (𝓝 0) := by
    simpa only [sub_zero] using lower_power neg
  have lim := (dominant_limit G).mul pow
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'

theorem rising (pos : 0 < dominant G) : Tendsto (charge G) atTop atTop := by
  have lim := (dominant_limit G).pos_mul_atTop (amplitude_pos G) (tendsto_rpow_atTop pos)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'

theorem flat (zero : dominant G = 0) :
    Tendsto (charge G) atTop (𝓝 (amplitude G)) := by
  simpa only [zero, Real.rpow_zero, div_one] using dominant_limit G

theorem eventual_service
    (small : dominant G < 0 ∨ dominant G = 0 ∧ amplitude G < 1) :
    ∀ᶠ x in atTop, requests G x ∈ feasible G.ports (resources G x) := by
  have lt : ∀ᶠ x in atTop, charge G x < 1 := by
    rcases small with neg | ⟨zero, low⟩
    · exact (falling G neg).eventually (gt_mem_nhds zero_lt_one)
    · exact (flat G zero).eventually (gt_mem_nhds low)
  filter_upwards [eventually_gt_atTop (0 : ℝ), lt] with x hx h
  exact (scale_feasible G hx).mpr h.le

theorem eventual_overload
    (large : 0 < dominant G ∨ dominant G = 0 ∧ 1 < amplitude G) :
    ∀ᶠ x in atTop, requests G x ∉ feasible G.ports (resources G x) := by
  have gt : ∀ᶠ x in atTop, 1 < charge G x := by
    rcases large with pos | ⟨zero, high⟩
    · exact (rising G pos).eventually (eventually_gt_atTop 1)
    · exact (flat G zero).eventually (lt_mem_nhds high)
  filter_upwards [eventually_gt_atTop (0 : ℝ), gt] with x hx h
  exact fun fit => h.not_ge ((scale_feasible G hx).mp fit)

end TST.Bottleneck
