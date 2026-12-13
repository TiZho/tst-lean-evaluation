module

public import TST.CriticalRecovery
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace TST.Capacity.Critical
open Finset Recovery Filter Topology

private theorem reciprocal_mix {x y a b Q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) (hq : 0 ≤ Q)
    (pos : 0 < a * x + b * y) :
    Q / (a * x + b * y) ≤ a * (Q / x) + b * (Q / y) := by
  rw [div_le_iff₀ pos]
  have eq : (a * (Q / x) + b * (Q / y)) * (a * x + b * y) =
      (a + b)^2 * Q + a * b * Q * (x - y)^2 / (x * y) := by
    field_simp
    ring
  rw [eq, sum, one_pow, one_mul]
  exact le_add_of_nonneg_right (by positivity)

variable {J I : Type*} [DecidableEq J] [Fintype I] [Fintype J]
  {p : I → Finset J} {μ ν : I → ℝ} {d q e : J → ℝ} {R ρ : ℝ}

/-- 32.4. Convexity holds across changes of active cut. -/
theorem regularity (cov : Covered p μ) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : Threshold p μ d R) :
    ContinuousOn (duration p μ d q) (Set.Ico 0 R) ∧
    MonotoneOn (duration p μ d q) (Set.Ico 0 R) ∧
    ConvexOn ℝ (Set.Ico 0 R) (duration p μ d q) := by
  have margin (r : ℝ) (hr : r ∈ Set.Ico 0 R) (A : Finset J) (ne : A.Nonempty) :
      0 < cut p μ A - r * demand d A := by
    have le := stable_below cov hd h hr.2 A ne
    rw [demand_scale] at le
    exact sub_pos.mpr le
  refine ⟨?_, ?_, convex_Ico _ _, ?_⟩
  · intro r hr
    apply ContinuousAt.continuousWithinAt
    exact continuous_duration fun A ne => Or.inr (sub_pos.mp (margin r hr A ne))
  · intro x _ y hy le
    apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    apply le_trans _ (delay_le p μ (scaled y d) q A)
    by_cases ne : A.Nonempty
    · rw [delay, delay, demand_scale, demand_scale]
      exact div_le_div_of_nonneg_left (demand_nn hq A) (margin y hy A ne)
        (sub_le_sub_left (mul_le_mul_of_nonneg_right le (demand_nn hd A)) _)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  · intro x hx y hy a b ha hb sum
    have hz := (convex_Ico (𝕜 := ℝ) (0 : ℝ) R) hx hy ha hb sum
    apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    simp only [smul_eq_mul] at hz ⊢
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (delay_le p μ (scaled x d) q A) ha)
      (mul_le_mul_of_nonneg_left (delay_le p μ (scaled y d) q A) hb))
    by_cases ne : A.Nonempty
    · have eq : cut p μ A - (a * x + b * y) * demand d A =
          a * (cut p μ A - x * demand d A) + b * (cut p μ A - y * demand d A) := by
        linear_combination -(cut p μ A) * sum
      have pos := margin _ hz A ne
      rw [eq] at pos
      simp only [delay, demand_scale, eq]
      exact reciprocal_mix (margin _ hx A ne) (margin _ hy A ne) ha hb sum (demand_nn hq A) pos
    · simp [not_nonempty_iff_eq_empty.mp ne]

/-- Even at ties, the one-sided slopes exist and are ordered. -/
theorem one_sided (cov : Covered p μ) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h : Threshold p μ d R) (hr : ρ ∈ Set.Ioo 0 R) :
    let f := duration p μ d q
    HasDerivWithinAt f (derivWithin f (Set.Iio ρ) ρ) (Set.Iio ρ) ρ ∧
    HasDerivWithinAt f (derivWithin f (Set.Ioi ρ) ρ) (Set.Ioi ρ) ρ ∧
    derivWithin f (Set.Iio ρ) ρ ≤ derivWithin f (Set.Ioi ρ) ρ := by
  have convex := (regularity cov hd hq h).2.2
  have mem : ρ ∈ interior (Set.Ico 0 R) := by rwa [interior_Ico]
  exact ⟨convex.hasDerivWithinAt_leftDeriv_of_mem_interior mem,
    convex.hasDerivWithinAt_rightDeriv_of_mem_interior mem,
    convex.leftDeriv_le_rightDeriv_of_mem_interior mem⟩

/-- A strict maximizer at one point remains active locally by finiteness. -/
theorem locally_active (hs : Stable p μ (scaled ρ d)) (A : Finset J)
    (best : ∀ B, B ≠ A → delay p μ (scaled ρ d) q B < delay p μ (scaled ρ d) q A) :
    ∀ᶠ r in 𝓝 ρ, duration p μ d q r = delay p μ (scaled r d) q A := by
  have cont (B : Finset J) : ContinuousAt (fun r => delay p μ (scaled r d) q B) ρ := by
    by_cases ne : B.Nonempty
    · have lt := hs B ne
      rw [demand_scale] at lt
      simp only [delay, demand_scale]
      exact continuousAt_const.div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (sub_pos.mpr lt).ne'
    · simp [not_nonempty_iff_eq_empty.mp ne, continuousAt_const]
  have near : ∀ᶠ r in 𝓝 ρ, ∀ B, delay p μ (scaled r d) q B ≤ delay p μ (scaled r d) q A := by
    apply eventually_all.mpr
    intro B
    by_cases eq : B = A
    · exact Eventually.of_forall fun _ => by rw [eq]
    · exact ((cont B).eventually_lt (cont A) (best B eq)).mono fun _ lt => lt.le
  filter_upwards [near] with r le
  exact le_antisymm ((sup'_le_iff univ_nonempty _).mpr fun B _ => le B) (delay_le _ _ _ _ _)

/-- Elasticity is the derivative in log coordinates, on a neighborhood
where a single formula for the optimal duration applies. -/
theorem elasticity (hs : Stable p μ (scaled ρ d)) (hq : 0 ≤ q) (nz : q ≠ 0)
    (hr : 0 < ρ) (A : Finset J)
    (active : ∀ᶠ r in 𝓝 ρ, duration p μ d q r = delay p μ (scaled r d) q A) :
    HasDerivAt (fun u => Real.log (duration p μ d q (Real.exp u)))
      (ρ * demand d A / (cut p μ A - ρ * demand d A)) (Real.log ρ) := by
  have nonzero : duration p μ d q ρ ≠ 0 := mt (time_zero_iff hs hq).mp nz
  rw [active.self_of_nhds, delay, demand_scale] at nonzero
  have den : cut p μ A - ρ * demand d A ≠ 0 := fun z => nonzero (by rw [z, div_zero])
  have num : demand q A ≠ 0 := fun z => nonzero (by rw [z, zero_div])
  have de : HasDerivAt Real.exp ρ (Real.log ρ) := by
    simpa only [Real.exp_log hr] using Real.hasDerivAt_exp (Real.log ρ)
  have diff := (hasDerivAt_const (Real.log ρ) (cut p μ A)).sub (de.mul_const (demand d A))
  have raw := (hasDerivAt_const (Real.log ρ) (demand q A)).div diff (by
    simpa only [Pi.sub_apply, Real.exp_log hr] using den)
  have logdiff := raw.log (by simpa only [Pi.sub_apply, Pi.div_apply, Real.exp_log hr] using nonzero)
  simp only [Pi.div_apply, Pi.sub_apply, Real.exp_log hr, zero_mul, zero_sub, mul_neg, neg_neg] at logdiff
  convert logdiff.congr_of_eventuallyEq (f₁ := fun u =>
    Real.log (duration p μ d q (Real.exp u))) ?_ using 1
  · field_simp
  · have lim : Tendsto Real.exp (𝓝 (Real.log ρ)) (𝓝 ρ) := by
      simpa only [Real.exp_log hr] using (Real.continuous_exp.tendsto (Real.log ρ))
    filter_upwards [lim.eventually active] with u eq
    rw [eq, delay, demand_scale]

omit [Fintype J] in
theorem margin_order (cap : ν ≤ μ) (arr : d ≤ e) (hr : 0 ≤ ρ) (A : Finset J) :
    cut p ν A - demand (scaled ρ e) A ≤ cut p μ A - demand (scaled ρ d) A := by
  apply sub_le_sub
  · apply sum_le_sum
    intro i _
    unfold contribution
    split
    · exact cap i
    · exact le_rfl
  · rw [demand_scale, demand_scale]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => arr j) hr

/-- 32.5. Strict margins at the adverse corner guarantee stability for
every admissible realization, including when the arrival vector is zero. -/
theorem robust_bound (cap : ν ≤ μ) (arr : d ≤ e) (hr : 0 ≤ ρ) (hq : 0 ≤ q)
    (hs : Stable p ν (scaled ρ e)) :
    Stable p μ (scaled ρ d) ∧ duration p μ d q ρ ≤ duration p ν e q ρ := by
  constructor
  · intro A ne
    exact sub_pos.mp ((sub_pos.mpr (hs A ne)).trans_le (margin_order cap arr hr A))
  · apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    apply le_trans _ (delay_le p ν (scaled ρ e) q A)
    by_cases ne : A.Nonempty
    · exact div_le_div_of_nonneg_left (demand_nn hq A) (sub_pos.mpr (hs A ne))
        (margin_order cap arr hr A)
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem worst_corner (hr : 0 ≤ ρ) (hq : 0 ≤ q) (hs : Stable p ν (scaled ρ e))
    (allowed : Set ((I → ℝ) × (J → ℝ))) (corner : (ν, e) ∈ allowed)
    (box : ∀ z ∈ allowed, ν ≤ z.1 ∧ z.2 ≤ e) :
    IsGreatest ((fun z => duration p z.1 z.2 q ρ) '' allowed) (duration p ν e q ρ) := by
  refine ⟨⟨_, corner, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (robust_bound (box z hz).1 (box z hz).2 hr hq hs).2

theorem margin_loss (Q : ℝ) {m ε : ℝ} (loss : 0 < ε) (lt : ε < m) :
    Q / (m - ε) = m / (m - ε) * (Q / m) ∧ 1 < m / (m - ε) := by
  have pos := loss.trans lt
  have gap := sub_pos.mpr lt
  constructor
  · field_simp
  · rw [one_lt_div gap]
    exact sub_lt_self _ loss

end TST.Capacity.Critical
