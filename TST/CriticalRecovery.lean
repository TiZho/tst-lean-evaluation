module

public import TST.CriticalMargin

@[expose] public section
noncomputable section
namespace TST.Capacity.Critical
open Finset Recovery Filter Topology

variable {J I : Type*} [DecidableEq J] [Fintype I] {p : I → Finset J}
  {μ : I → ℝ} {d q : J → ℝ} {R B ρ T : ℝ}

/-- Positive-flow cuts that saturate at the threshold. -/
def CriticalCut (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (R : ℝ) (A : Finset J) :=
  0 < demand d A ∧ R * demand d A = cut p μ A

def Coefficient (p : I → Finset J) (μ : I → ℝ) (d q : J → ℝ) (R B : ℝ) :=
  IsGreatest ((fun A => demand q A / demand d A) '' {A | CriticalCut p μ d R A}) B

theorem critical_delay {A : Finset J} (hc : CriticalCut p μ d R A) (q : J → ℝ) (ρ : ℝ) :
    delay p μ (scaled ρ d) q A = (demand q A / demand d A) / (R - ρ) := by
  rw [delay, demand_scale, ← hc.2, ← sub_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem slack (cov : Covered p μ) (hd : 0 ≤ d) (h : Threshold p μ d R)
    {A : Finset J} (ne : A.Nonempty) (reg : ¬ CriticalCut p μ d R A) :
    R * demand d A < cut p μ A := by
  refine (h.bound A).lt_of_ne fun eq => reg ⟨?_, eq⟩
  exact (demand_nn hd A).lt_of_ne fun z => by
    rw [← z, mul_zero] at eq
    exact (cov A ne).ne eq

theorem coefficient_zero (hq : 0 ≤ q) (b : Coefficient p μ d q R B) :
    B = 0 ↔ ∀ A, CriticalCut p μ d R A → demand q A = 0 := by
  constructor
  · intro z A hc
    have le : demand q A / demand d A ≤ B := b.2 ⟨A, hc, rfl⟩
    rw [z, div_le_iff₀ hc.1, zero_mul] at le
    exact le_antisymm le (demand_nn hq A)
  · intro zero
    obtain ⟨A, hc, eq⟩ := b.1
    simpa [zero A hc] using eq.symm

theorem no_hit [Fintype J] (hm : 0 ≤ μ) (b : Coefficient p μ d q R B) (pos : 0 < B)
    {C : J → ℝ} {r : ℝ → J → ℝ} :
    ¬ Hits p μ (scaled R d) q C r T := by
  intro hit
  obtain ⟨A, hc, eq⟩ := b.1
  have le := hit.cut_bound hm A
  change CriticalCut p μ d R A at hc
  rw [demand_scale, hc.2, add_le_iff_nonpos_left] at le
  exact pos.not_ge (eq ▸ div_nonpos_of_nonpos_of_nonneg le hc.1.le)

variable [Fintype J]

theorem coefficient_exists (h : Threshold p μ d R) (hq : 0 ≤ q) :
    ∃ B, 0 ≤ B ∧ Coefficient p μ d q R B := by
  classical
  let s := univ.filter (CriticalCut p μ d R)
  obtain ⟨A, pos, eq⟩ := h.tight
  have ne : s.Nonempty := ⟨A, mem_filter.mpr ⟨mem_univ _, pos, eq⟩⟩
  obtain ⟨M, mem, best⟩ := exists_max_image s (fun K => demand q K / demand d K) ne
  have hc := (mem_filter.mp mem).2
  refine ⟨_, div_nonneg (demand_nn hq M) hc.1.le, ⟨M, hc, rfl⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact best K (mem_filter.mpr ⟨mem_univ _, hK⟩)

/-- The real-valued formula is an optimal time only on the feasible branch.
At zero margin, Lean's totalized division contributes zero to this maximum. -/
def duration (p : I → Finset J) (μ : I → ℝ) (d q : J → ℝ) (ρ : ℝ) :=
  time p μ (scaled ρ d) q

theorem subcritical_minimum (hm : 0 ≤ μ) (cov : Covered p μ) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (h : Threshold p μ d R) (hr : 0 ≤ ρ) (lt : ρ < R) :
    IsLeast {T | Clears p μ (scaled ρ d) q T} (duration p μ d q ρ) := by
  have hs := stable_below cov hd h lt
  refine ⟨(deadline_iff hm (scaled_nonneg hd hr) hq le_rfl hs).mpr le_rfl, ?_⟩
  rintro _ ⟨_, hit, _⟩
  exact hit.lower hm hs

/-- The noncritical part is bounded by the endpoint maximum. -/
theorem squeeze (cov : Covered p μ) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : Threshold p μ d R) (b : Coefficient p μ d q R B) (lt : ρ < R) :
    B / (R - ρ) ≤ duration p μ d q ρ ∧
    duration p μ d q ρ ≤ max (B / (R - ρ)) (duration p μ d q R) := by
  constructor
  · obtain ⟨A, hc, eq⟩ := b.1
    rw [← eq, ← critical_delay (show CriticalCut p μ d R A from hc)]
    exact delay_le _ _ _ _ _
  · apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    by_cases hc : CriticalCut p μ d R A
    · rw [critical_delay hc]
      exact le_max_of_le_left (div_le_div_of_nonneg_right (b.2 ⟨A, hc, rfl⟩) (sub_nonneg.mpr lt.le))
    apply le_max_of_le_right
    apply le_trans _ (delay_le p μ (scaled R d) q A)
    by_cases ne : A.Nonempty
    · rw [delay, delay, demand_scale, demand_scale]
      exact div_le_div_of_nonneg_left (demand_nn hq A)
        (sub_pos.mpr (slack cov hd h ne hc))
        (sub_le_sub_left (mul_le_mul_of_nonneg_right lt.le (demand_nn hd A)) _)
    · simp [not_nonempty_iff_eq_empty.mp ne]

private theorem pole_tendsto (R : ℝ) (pos : 0 < B) :
    Tendsto (fun ρ => B / (R - ρ)) (𝓝[<] R) atTop := by
  apply tendsto_atTop.2
  intro M
  have small : M * (R - R) < B := by simpa
  have cont : ContinuousAt (fun x => M * (R - x)) R :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  filter_upwards [self_mem_nhdsWithin,
    (cont.eventually (gt_mem_nhds small)).filter_mono nhdsWithin_le_nhds] with x hx h
  exact (le_div_iff₀ (sub_pos.mpr hx)).mpr (le_of_lt h)

/-- 32.3, positive branch. Equality on a left neighborhood is stronger than
asymptotic equivalence. -/
theorem exact_pole (cov : Covered p μ) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : Threshold p μ d R) (b : Coefficient p μ d q R B) (pos : 0 < B) :
    (∀ᶠ ρ in 𝓝[<] R, duration p μ d q ρ = B / (R - ρ)) ∧
    Tendsto (duration p μ d q) (𝓝[<] R) atTop := by
  have lim := pole_tendsto R pos
  have eq : ∀ᶠ ρ in 𝓝[<] R, duration p μ d q ρ = B / (R - ρ) := by
    filter_upwards [self_mem_nhdsWithin, lim.eventually (eventually_ge_atTop (duration p μ d q R))]
      with ρ lt big
    obtain ⟨lo, hi⟩ := squeeze cov hd hq h b (show ρ < R from lt)
    exact le_antisymm (hi.trans (max_le le_rfl big)) lo
  exact ⟨eq, lim.congr' (eq.mono fun _ e => e.symm)⟩


/-- Continuity of a finite maximum, including removable zero-stock terms. -/
theorem continuous_duration
    (reg : ∀ A : Finset J, A.Nonempty →
      demand q A = 0 ∨ ρ * demand d A < cut p μ A) :
    ContinuousAt (duration p μ d q) ρ := by
  apply ContinuousAt.finset_sup'_apply
    (f := fun A r => delay p μ (scaled r d) q A) univ_nonempty
  intro A _
  by_cases ne : A.Nonempty
  · rcases reg A ne with z | lt
    · simp [delay, z, continuousAt_const]
    · simp only [delay, demand_scale]
      exact continuousAt_const.div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (sub_pos.mpr lt).ne'
  · simp [not_nonempty_iff_eq_empty.mp ne, continuousAt_const]

/-- At the threshold the formula discards saturated terms. Its operational
meaning still requires zero stock on them. -/
theorem endpoint_formula (h : Threshold p μ d R) (q : J → ℝ) :
    IsGreatest (insert 0 ((delay p μ (scaled R d) q) ''
      {A | A.Nonempty ∧ R * demand d A < cut p μ A})) (duration p μ d q R) := by
  constructor
  · obtain ⟨A, _, eq⟩ := exists_mem_eq_sup' univ_nonempty (delay p μ (scaled R d) q)
    unfold duration time
    rw [eq]
    by_cases ne : A.Nonempty
    · rcases (h.bound A).eq_or_lt with tight | lt
      · simp [delay, demand_scale, tight]
      · exact Set.mem_insert_of_mem _ ⟨A, ⟨ne, lt⟩, rfl⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  · rintro _ (rfl | ⟨A, _, rfl⟩)
    · exact time_nonneg _ _ _ _
    · exact delay_le _ _ _ _ _

/-- 32.3, bounded branch. The limit is achieved with maintenance of zero. -/
theorem bounded_limit (hm : 0 ≤ μ) (cov : Covered p μ) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : Threshold p μ d R) (b : Coefficient p μ d q R 0) :
    (∀ ρ < R, duration p μ d q ρ ≤ duration p μ d q R) ∧
    Tendsto (duration p μ d q) (𝓝[<] R) (𝓝 (duration p μ d q R)) ∧
    IsLeast {T | Clears p μ (scaled R d) q T} (duration p μ d q R) := by
  have zero := (coefficient_zero hq b).mp rfl
  have reg : ∀ A : Finset J, A.Nonempty →
      demand q A = 0 ∨ R * demand d A < cut p μ A := by
    intro A ne
    by_cases hc : CriticalCut p μ d R A
    · exact Or.inl (zero A hc)
    · exact Or.inr (slack cov hd h ne hc)
  have nn : 0 ≤ duration p μ d q R := time_nonneg _ _ _ _
  refine ⟨fun r lt => (squeeze cov hd hq h b lt).2.trans (max_le ?_ le_rfl),
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_duration reg), ⟨?_, ?_⟩⟩
  · rwa [zero_div]
  · have flow : ∀ A, demand (scaled R d) A ≤ cut p μ A := by
      intro A
      rw [demand_scale]
      exact h.bound A
    apply clears_of_bounds hm (scaled_nonneg hd h.positive.le) hq nn flow
    intro A
    rcases (flow A).eq_or_lt with tight | lt
    · rw [tight, sub_self, mul_zero]
      by_cases ne : A.Nonempty
      · rw [demand_scale] at tight
        exact (reg A ne).resolve_right (not_lt.mpr tight.ge) |>.le
      · simp [not_nonempty_iff_eq_empty.mp ne, demand]
    · exact (div_le_iff₀ (sub_pos.mpr lt)).mp (delay_le p μ (scaled R d) q A)
  · rintro T ⟨_, hit, _⟩
    apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    unfold delay
    have le := hit.cut_bound hm A
    rw [demand_scale] at le ⊢
    rcases (h.bound A).eq_or_lt with tight | lt
    · rw [tight, sub_self, div_zero]
      exact hit.nonneg
    · rw [div_le_iff₀ (sub_pos.mpr lt)]
      linarith

theorem empty_stock (p : I → Finset J) (μ : I → ℝ) (d : J → ℝ) (ρ : ℝ) :
    duration p μ d 0 ρ = 0 := by
  refine le_antisymm ((sup'_le_iff univ_nonempty _).mpr ?_) (time_nonneg _ _ _ _)
  intro A _
  simp [delay, demand]

end TST.Capacity.Critical
