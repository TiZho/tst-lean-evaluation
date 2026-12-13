module

public import TST.CutRecovery

@[expose] public section
noncomputable section
namespace TST.Capacity.Critical
open Finset Recovery

variable {J I : Type*} {d q : J → ℝ} {μ : I → ℝ} {ρ R T : ℝ}

def scaled (ρ : ℝ) (d : J → ℝ) (j : J) := ρ * d j

theorem scaled_nonneg (hd : 0 ≤ d) (hr : 0 ≤ ρ) : 0 ≤ scaled ρ d :=
  fun j => mul_nonneg hr (hd j)

theorem demand_scale (ρ : ℝ) (d : J → ℝ) (A : Finset J) :
    demand (scaled ρ d) A = ρ * demand d A := by
  simp only [demand, scaled, mul_sum]

theorem demand_nn (hd : 0 ≤ d) (A : Finset J) : 0 ≤ demand d A :=
  sum_nonneg fun j _ => hd j

/-- Only cuts with positive nominal demand enter the minimum. -/
def Minimum (d : J → ℝ) (k : Finset J → ℝ) (R : ℝ) : Prop :=
  IsLeast ((fun A => k A / demand d A) '' {A | 0 < demand d A}) R

variable {k : Finset J → ℝ}

theorem scale_bounds (hd : 0 ≤ d) (m : Minimum d k R) :
    (∀ A, ρ * demand d A ≤ k A) ↔
      (∀ A, demand d A = 0 → 0 ≤ k A) ∧ ρ ≤ R := by
  constructor
  · intro h
    obtain ⟨A, pos, eq⟩ := m.1
    exact ⟨fun B z => by simpa [z] using h B, eq ▸ (le_div_iff₀ pos).mpr (h A)⟩
  · rintro ⟨zero, le⟩ A
    rcases (demand_nn hd A).eq_or_lt with z | pos
    · simpa only [← z, mul_zero] using zero A z.symm
    · exact (le_div_iff₀ pos).mp (le.trans (m.2 ⟨A, pos, rfl⟩))

variable [DecidableEq J] [Fintype I] {p : I → Finset J}

def Covered (p : I → Finset J) (μ : I → ℝ) : Prop :=
  ∀ A : Finset J, A.Nonempty → 0 < cut p μ A

theorem covered (hm : ∀ i, 0 < μ i) (neighbors : ∀ j, ∃ i, j ∈ p i) :
    Covered p μ := by
  rintro A ⟨j, hj⟩
  obtain ⟨i, hi⟩ := neighbors j
  apply sum_pos'
  · intro l _
    unfold contribution
    split
    · exact (hm l).le
    · exact le_rfl
  · exact ⟨i, mem_univ i, by
      rw [contribution, ite_eq_left (show (A ∩ p i).Nonempty from ⟨j, mem_inter.mpr ⟨hj, hi⟩⟩)]
      exact hm i⟩

/-- An attained threshold includes the endpoint, even when some cuts carry no flow. -/
structure Threshold (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (R : ℝ) : Prop where
  positive : 0 < R
  bound : ∀ A, R * demand d A ≤ cut p μ A
  tight : ∃ A, 0 < demand d A ∧ R * demand d A = cut p μ A

theorem stable_below (cov : Covered p μ) (hd : 0 ≤ d) (h : Threshold p μ d R)
    (lt : ρ < R) : Stable p μ (scaled ρ d) := by
  intro A ne
  rw [demand_scale]
  rcases (demand_nn hd A).eq_or_lt with z | pos
  · rw [← z, mul_zero]
    exact cov A ne
  · exact (mul_lt_mul_of_pos_right lt pos).trans_le (h.bound A)

theorem ratio_scale (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (hr : 0 ≤ ρ)
    (A : Finset J) :
    ratio p μ (scaled ρ d) A = ENNReal.ofReal ρ * ratio p μ d A := by
  rw [ratio, ratio, demand_scale, ENNReal.ofReal_mul hr, mul_div_assoc]

variable [Fintype J]

omit [DecidableEq J] in
theorem minimum_exists (hd : 0 ≤ d) (nz : d ≠ 0) (k : Finset J → ℝ) :
    ∃ R, Minimum d k R := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  let s := univ.filter (fun A : Finset J => 0 < demand d A)
  have ne : s.Nonempty := by
    refine ⟨{j}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa [demand] using lt_of_le_of_ne (hd j) (Ne.symm hj)
  obtain ⟨A, mem, best⟩ := exists_min_image s (fun B => k B / demand d B) ne
  refine ⟨_, ⟨A, (mem_filter.mp mem).2, rfl⟩, ?_⟩
  rintro _ ⟨B, pos, rfl⟩
  exact best B (mem_filter.mpr ⟨mem_univ _, pos⟩)

theorem threshold_exists (hm : 0 ≤ μ) (cov : Covered p μ) (hd : 0 ≤ d) (nz : d ≠ 0) :
    ∃ R, Threshold p μ d R ∧ Minimum d (cut p μ) R := by
  obtain ⟨R, m⟩ := minimum_exists hd nz (cut p μ)
  obtain ⟨A, pos, eq⟩ := m.1
  have ne : A.Nonempty := by
    by_contra empty
    simp [not_nonempty_iff_eq_empty.mp empty, demand] at pos
  refine ⟨R, ⟨eq ▸ div_pos (cov A ne) pos,
    (scale_bounds hd m).mpr ⟨fun B _ => cut_nonneg hm p univ B, le_rfl⟩,
    A, pos, ((eq_div_iff (ne_of_gt pos)).mp eq.symm)⟩, m⟩

omit [Fintype J] in
theorem peak_scale (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (hr : 0 ≤ ρ) :
    peak p μ (scaled ρ d) = ENNReal.ofReal ρ * peak p μ d := by
  simp only [peak, ENNReal.mul_iSup, ratio_scale p μ d hr]

omit [Fintype J] in
theorem active_iff (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (hr : 0 < ρ)
    (A : Finset J) :
    ratio p μ (scaled ρ d) A = peak p μ (scaled ρ d) ↔ ratio p μ d A = peak p μ d := by
  rw [ratio_scale _ _ _ hr.le, peak_scale _ _ _ hr.le,
    ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]

omit [Fintype J] in
theorem saturated_iff (cov : Covered p μ) (hd : 0 ≤ d)
    {A : Finset J} (ne : A.Nonempty) :
    demand (scaled R d) A = cut p μ A ↔
      0 < demand d A ∧ cut p μ A / demand d A = R := by
  rw [demand_scale]
  constructor
  · intro eq
    have pos := (demand_nn hd A).lt_of_ne (by
      intro z
      rw [← z, mul_zero] at eq
      exact (cov A ne).ne eq)
    exact ⟨pos, (div_eq_iff pos.ne').mpr eq.symm⟩
  · rintro ⟨pos, eq⟩
    exact ((div_eq_iff pos.ne').mp eq).symm

/-- 32.1. The endpoint is feasible and a positive-demand cut certifies optimality. -/
theorem capacity_limit (hm : 0 ≤ μ) (hd : 0 ≤ d) (h : Threshold p μ d R) :
    IsGreatest {ρ | 0 ≤ ρ ∧ scaled ρ d ∈ feasible p μ} R ∧
    Minimum d (cut p μ) R ∧ peak p μ d = (ENNReal.ofReal R)⁻¹ := by
  obtain ⟨A, pos, eq⟩ := h.tight
  have fit := (feasible_iff (p := p) hm (scaled_nonneg hd h.positive.le)).mpr
    (fun B => by rw [demand_scale]; exact h.bound B)
  refine ⟨⟨⟨h.positive.le, fit⟩, ?_⟩, ⟨⟨A, pos, (div_eq_iff pos.ne').mpr eq.symm⟩, ?_⟩, ?_⟩
  · rintro r ⟨hr, f⟩
    have le := (feasible_iff hm (scaled_nonneg hd hr)).mp f A
    rw [demand_scale, ← eq] at le
    exact le_of_mul_le_mul_right le pos
  · rintro _ ⟨B, hp, rfl⟩
    exact (le_div_iff₀ hp).mpr (h.bound B)
  · have one : peak p μ (scaled R d) = 1 := by
      refine le_antisymm ((nominal_iff hm (scaled_nonneg hd h.positive.le)).mp fit)
        (le_trans ?_ (le_iSup (ratio p μ (scaled R d)) A))
      have cp : 0 < cut p μ A := eq ▸ mul_pos h.positive pos
      rw [ratio, demand_scale, eq, ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr cp)
        ENNReal.ofReal_ne_top]
    have nz := ENNReal.ofReal_ne_zero_iff.mpr h.positive
    apply (ENNReal.mul_right_inj nz ENNReal.ofReal_ne_top).mp
    rw [← peak_scale p μ d h.positive.le, one, ENNReal.mul_inv_cancel nz ENNReal.ofReal_ne_top]

theorem zero_demand (hm : 0 ≤ μ) (p : I → Finset J) (ρ : ℝ) :
    scaled ρ 0 ∈ feasible p μ := by
  have z : scaled ρ (0 : J → ℝ) = 0 := by ext; simp [scaled]
  rw [z]
  exact (feasible_iff hm le_rfl).mpr fun A => by
    simpa [demand, cut] using cut_nonneg hm p univ A

/-- The ceiling is the initial stock itself, including after the deadline. -/
def Clears (p : I → Finset J) (μ : I → ℝ) (d q : J → ℝ) (T : ℝ) : Prop :=
  ∃ r, Hits p μ d q q r T ∧ ∀ t, T ≤ t → stock d q r t = 0

/-- Integrated balance suffices even without strict margins, provided the
arrival vector can be maintained. This includes a zero deadline. -/
theorem clears_of_bounds (hm : 0 ≤ μ) (hd : 0 ≤ d) (hq : 0 ≤ q) (ht : 0 ≤ T)
    (flow : ∀ A, demand d A ≤ cut p μ A)
    (bounds : ∀ A, demand q A ≤ T * (cut p μ A - demand d A)) :
    Clears p μ d q T := by
  have zero : T = 0 → q = 0 := by
    intro z
    funext j
    exact le_antisymm (by simpa [z, demand] using bounds {j}) (hq j)
  have last := fun t (le : T ≤ t) => funext (stock_after d q ht zero le)
  refine ⟨service d q T, ⟨ht, ?_, fun _ hs => service_integrable d q ht hs,
    fun _ hs => stock_bounds d hq ht zero hs, last T le_rfl⟩, last⟩
  intro s hs
  unfold service
  split
  next h =>
    have pos := hs.trans_lt h
    apply (feasible_iff hm (fun j => add_nonneg (hd j) (div_nonneg (hq j) ht))).mpr
    intro A
    change (∑ j ∈ A, (d j + q j / T)) ≤ _
    rw [sum_add_distrib, ← sum_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ pos, mul_comm]
    exact bounds A
  next => exact (feasible_iff hm hd).mpr flow

/-- 32.2. Arbitrary service schedules are tested against the same deadline. -/
theorem deadline (hm : 0 ≤ μ) (hd : 0 ≤ d) (hq : 0 ≤ q) (ht : 0 < T) (hr : 0 ≤ ρ) :
    Clears p μ (scaled ρ d) q T ↔
      ∀ A, ρ * demand d A ≤ cut p μ A - demand q A / T := by
  constructor
  · rintro ⟨r, hit, _⟩ A
    have le := hit.cut_bound hm A
    rw [demand_scale] at le
    rw [le_sub_comm, div_le_iff₀ ht]
    linarith
  · intro h
    apply clears_of_bounds hm (scaled_nonneg hd hr) hq ht.le
    · intro A
      rw [demand_scale]
      exact (h A).trans (sub_le_self _ (div_nonneg (demand_nn hq A) ht.le))
    · intro A
      rw [demand_scale, mul_comm, ← div_le_iff₀ ht, le_sub_comm]
      exact h A

theorem deadline_interval (hm : 0 ≤ μ) (hd : 0 ≤ d) (hq : 0 ≤ q) (ht : 0 < T)
    (m : Minimum d (fun A => cut p μ A - demand q A / T) R) :
    {ρ | 0 ≤ ρ ∧ Clears p μ (scaled ρ d) q T} =
      if ∀ A, demand d A = 0 → demand q A / T ≤ cut p μ A then Set.Icc 0 R else ∅ := by
  ext ρ
  by_cases hr : 0 ≤ ρ
  · simp only [Set.mem_ofPred_eq, hr, true_and, deadline hm hd hq ht hr, scale_bounds hd m,
      sub_nonneg]
    split <;> simp_all
  · split <;> simp [hr]

theorem deadline_zero (hm : 0 ≤ μ) (hq : 0 ≤ q) (ht : 0 < T) :
    {ρ | 0 ≤ ρ ∧ Clears p μ (scaled ρ 0) q T} =
      if ∀ A, demand q A / T ≤ cut p μ A then Set.Ici 0 else ∅ := by
  ext ρ
  by_cases hr : 0 ≤ ρ
  · split <;> rename_i test <;>
      simp only [Set.mem_ofPred_eq, deadline hm le_rfl hq ht hr, Set.mem_Ici,
        Set.notMem_empty, demand, Pi.zero_apply, sum_const_zero, mul_zero, sub_nonneg] at * <;>
      simp [hr, test]
  · split <;> simp [hr]

end TST.Capacity.Critical
