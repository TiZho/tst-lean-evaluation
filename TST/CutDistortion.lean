module

public import TST.SharedBottleneck
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace TST.Interaction
open Finset Capacity Capacity.Critical Bottleneck

section Signatures
variable {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}

/-- The order matters: a large value means that moving from f to g
can increase the peak. -/
def distortion (f g : ι → ℝ) := highest (fun i => f i / g i)

def logDistance (f g : ι → ℝ) :=
  highest (fun i => |Real.log (f i) - Real.log (g i)|)

theorem distortion_pos (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    0 < distortion f g := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (div_pos (hf i) (hg i)).trans_le (le_highest (fun j => f j / g j) i)

theorem log_distance_formula (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    logDistance f g = highest (fun i => |Real.log (f i / g i)|) := by
  unfold logDistance
  congr 1
  funext i
  rw [Real.log_div (hf i).ne' (hg i).ne']

theorem log_distance_nonneg (f g : ι → ℝ) : 0 ≤ logDistance f g := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg _).trans (le_highest (fun j => |Real.log (f j) - Real.log (g j)|) i)

theorem log_distance_symm (f g : ι → ℝ) : logDistance f g = logDistance g f := by
  unfold logDistance
  congr 1
  funext i
  exact abs_sub_comm _ _

theorem log_distance_triangle (f g h : ι → ℝ) :
    logDistance f h ≤ logDistance f g + logDistance g h := by
  apply (sup'_le_iff univ_nonempty _).mpr
  intro i _
  exact (abs_sub_le (Real.log (f i)) (Real.log (g i)) (Real.log (h i))).trans
    (add_le_add (le_highest (fun j => |Real.log (f j) - Real.log (g j)|) i)
      (le_highest (fun j => |Real.log (g j) - Real.log (h j)|) i))

theorem log_distance_zero (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    logDistance f g = 0 ↔ f = g := by
  constructor
  · intro z
    funext i
    have le := le_highest (fun j => |Real.log (f j) - Real.log (g j)|) i
    have eq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le.trans_eq z) (abs_nonneg _)))
    simpa only [Real.exp_log (hf i), Real.exp_log (hg i)] using congrArg Real.exp eq
  · rintro rfl
    simp [logDistance, highest]

theorem distortion_exp (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    distortion f g ≤ Real.exp (logDistance f g) := by
  rw [log_distance_formula hf hg]
  apply (sup'_le_iff univ_nonempty _).mpr
  intro i _
  rw [← Real.log_le_iff_le_exp (div_pos (hf i) (hg i))]
  exact (le_abs_self _).trans (le_highest (fun j => |Real.log (f j / g j)|) i)

end Signatures

variable {J I K : Type*} [DecidableEq J] [Fintype I] [Fintype K]
  {p : I → Finset J} {p' : K → Finset J} {c : I → ℝ} {b : K → ℝ} {d : J → ℝ}

def signature (p : I → Finset J) (c : I → ℝ) (A : Branch J) := cut p c A.val

theorem signature_pos (cov : Covered p c) (A : Branch J) : 0 < signature p c A :=
  cov A.val A.property

variable [Fintype J] [Nonempty J]

theorem zero_iff_equivalent (hc : 0 ≤ c) (hb : 0 ≤ b)
    (cov : Covered p c) (cov' : Covered p' b) :
    logDistance (signature p c) (signature p' b) = 0 ↔ feasible p c = feasible p' b := by
  rw [log_distance_zero (signature_pos cov) (signature_pos cov'), signature_complete hc hb]
  constructor
  · intro eq
    funext A
    by_cases ne : A.Nonempty
    · exact congrFun eq ⟨A, ne⟩
    · simp [not_nonempty_iff_eq_empty.mp ne, cut]
  · intro eq
    funext A
    rw [signature, signature, eq]

theorem positive_peak (cov : Covered p c) (hd : 0 ≤ d) (nz : d ≠ 0) :
    0 < realPeak p c d := by
  obtain ⟨A, mem⟩ := has_active (loadRatio p c d)
  have pos := active_demand_pos cov hd nz mem
  exact (div_pos pos (cov _ A.property)).trans_le (le_highest (loadRatio p c d) A)

theorem compare_peak (cov : Covered p c) (cov' : Covered p' b) (hd : 0 ≤ d) :
    realPeak p' b d ≤ distortion (signature p c) (signature p' b) * realPeak p c d := by
  apply (sup'_le_iff univ_nonempty _).mpr
  intro A _
  have cp := cov A.val A.property
  have bp := cov' A.val A.property
  have eq : loadRatio p' b d A =
      (signature p c A / signature p' b A) * loadRatio p c d A := by
    unfold signature loadRatio
    field_simp
  rw [eq]
  exact mul_le_mul
    (le_highest (fun B => signature p c B / signature p' b B) A)
    (le_highest (loadRatio p c d) A) (div_nonneg (demand_nn hd _) cp.le)
    (distortion_pos (signature_pos cov) (signature_pos cov')).le

theorem exponential_bounds (cov : Covered p c) (cov' : Covered p' b) (hd : 0 ≤ d) :
    let δ := logDistance (signature p c) (signature p' b)
    Real.exp (-δ) * realPeak p c d ≤ realPeak p' b d ∧
    realPeak p' b d ≤ Real.exp δ * realPeak p c d := by
  intro δ
  constructor
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    apply (compare_peak cov' cov hd).trans
    apply mul_le_mul_of_nonneg_right _ (peak_nonneg cov' hd)
    unfold δ
    rw [log_distance_symm]
    exact distortion_exp (signature_pos cov') (signature_pos cov)
  · exact (compare_peak cov cov' hd).trans
      (mul_le_mul_of_nonneg_right (distortion_exp (signature_pos cov) (signature_pos cov'))
        (peak_nonneg cov hd))

/-- The saturating demand from Chapter 28 realizes the worst factor. -/
theorem witness (hc : 0 ≤ c) (cov : Covered p c) (cov' : Covered p' b) :
    ∃ d ∈ feasible p c, d ≠ 0 ∧ realPeak p c d = 1 ∧
      realPeak p' b d = distortion (signature p c) (signature p' b) := by
  obtain ⟨A, _, best⟩ := exists_mem_eq_sup' univ_nonempty
    (fun A => signature p c A / signature p' b A)
  obtain ⟨d, fit, eq⟩ := cut_attained p hc A.val
  have hd := feasible_nonneg fit
  have one : realPeak p c d = 1 := by
    apply le_antisymm ((feasible_peak hc hd cov).mp fit)
    have le := le_highest (loadRatio p c d) A
    rw [loadRatio, eq, div_self (cov _ A.property).ne'] at le
    exact le
  refine ⟨d, fit, ?_, one, ?_⟩
  · intro z
    have pos := cov _ A.property
    rw [← eq, z] at pos
    simp [demand] at pos
  · apply le_antisymm
    · simpa only [one, mul_one] using compare_peak cov cov' hd
    · have le := le_highest (loadRatio p' b d) A
      rw [loadRatio, eq] at le
      exact best.le.trans le

/-- 35.3. The supremum over nonzero nonnegative demands is an attained maximum. -/
theorem sharp_distortion (hc : 0 ≤ c) (cov : Covered p c) (cov' : Covered p' b) :
    IsGreatest ((fun d => realPeak p' b d / realPeak p c d) '' {d | 0 ≤ d ∧ d ≠ 0})
      (distortion (signature p c) (signature p' b)) := by
  obtain ⟨x, fit, nz, one, eq⟩ := witness hc cov cov'
  refine ⟨⟨x, ⟨feasible_nonneg fit, nz⟩, by simp only [one, eq, div_one]⟩, ?_⟩
  rintro _ ⟨d, ⟨hd, nonzero⟩, rfl⟩
  exact (div_le_iff₀ (positive_peak cov hd nonzero)).mpr (compare_peak cov cov' hd)


omit [Nonempty J] in
theorem scale_feasible_set (p : I → Finset J) (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    feasible p (scaled t c) = scaled t '' feasible p c := by
  ext y
  constructor
  · intro fit
    let x := scaled t⁻¹ y
    have nonneg : 0 ≤ x := scaled_nonneg (feasible_nonneg fit) (inv_nonneg.mpr ht.le)
    have eq : scaled t x = y := by
      funext j
      exact mul_inv_cancel_left₀ ht.ne' (y j)
    refine ⟨x, (feasible_iff hc nonneg).mpr ?_, eq⟩
    intro A
    have le := (feasible_iff (scaled_nonneg hc ht.le) (feasible_nonneg fit)).mp fit A
    change demand y A ≤ cut p (fun i => t * c i) A at le
    rw [← eq, demand_scale, cut_scale] at le
    exact le_of_mul_le_mul_left le ht
  · rintro ⟨x, fit, rfl⟩
    have hd := feasible_nonneg fit
    apply (feasible_iff (scaled_nonneg hc ht.le) (scaled_nonneg hd ht.le)).mpr
    intro A
    change demand (scaled t x) A ≤ cut p (fun i => t * c i) A
    rw [demand_scale, cut_scale]
    exact mul_le_mul_of_nonneg_left ((feasible_iff hc hd).mp fit A) ht.le

theorem inclusion_iff (hc : 0 ≤ c) (hb : 0 ≤ b) (cov : Covered p c) (cov' : Covered p' b)
    {t : ℝ} (ht : 0 < t) :
    feasible p c ⊆ scaled t '' feasible p' b ↔
      distortion (signature p c) (signature p' b) ≤ t := by
  rw [← scale_feasible_set p' hb ht]
  constructor
  · intro incl
    obtain ⟨x, fit, _, _, eq⟩ := witness hc cov cov'
    rw [← eq]
    exact (peak_budget hb cov' (feasible_nonneg fit) ht.le).mp (incl fit)
  · intro le x fit
    have hd := feasible_nonneg fit
    apply (peak_budget hb cov' hd ht.le).mpr
    exact (compare_peak cov cov' hd).trans
      ((mul_le_of_le_one_right (distortion_pos (signature_pos cov) (signature_pos cov')).le
        ((feasible_peak hc hd cov).mp fit)).trans le)

end TST.Interaction
