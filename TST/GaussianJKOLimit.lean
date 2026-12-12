module

public import TST.GaussianJKO

@[expose] public section
noncomputable section
namespace TST.GaussianJKO
open Set Filter
open scoped Topology

/-- Linear on each grid interval, through the actual iterates. -/
def interpolate (u : ℕ → ℝ) (h t : ℝ) :=
  let n := ⌊t / h⌋₊
  u n + (t - n*h) * ((u (n+1) - u n) / h)

section Euler
variable {D : Set ℝ} {F x : ℝ → ℝ} {u : ℕ → ℝ} {h : ℝ}

private theorem grid_bounds (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Icc (⌊t/h⌋₊ * h) (⌊t/h⌋₊ * h + h) := by
  refine ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le)), ?_⟩
  simpa only [add_mul, one_mul] using ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h))).le

private theorem secant (ode : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ c ∈ Icc a b, x b = x a + (b-a)*F (x c) := by
  rcases hab.eq_or_lt with rfl | lt
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by ring⟩
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope x (fun t => F (x t)) lt
    (fun t ht => (ode t (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => ode t (ha.trans ht.1.le))
  refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [eq, mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
  ring

private theorem discrete_speed (anti : AntitoneOn F D) (hh : 0 < h)
    (inside : ∀ n, u n ∈ D) (step : ∀ n, (u (n+1) - u n) / h = F (u (n+1))) (n : ℕ) :
    |F (u n)| ≤ |F (u 0)| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ ih
    rcases le_total (u n) (u (n+1)) with hn | hn
    · have hp : 0 ≤ F (u (n+1)) := (step n) ▸ div_nonneg (sub_nonneg.mpr hn) hh.le
      rw [abs_of_nonneg hp]
      exact (anti (inside n) (inside _) hn).trans (le_abs_self _)
    · have hp : F (u (n+1)) ≤ 0 := (step n) ▸ div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hn) hh.le
      rw [abs_of_nonpos hp]
      exact (neg_le_neg (anti (inside _) (inside n) hn)).trans (neg_le_abs _)

/-- Within one interval, either the error cannot increase in the given
direction, or the end of the implicit step lies on the other side of a
point on the exact curve. In that case the two remaining lengths sum
to at most h. -/
private theorem segment (anti : AntitoneOn F D) (ode : ∀ t ≥ 0, HasDerivAt x (F (x t)) t)
    (inside : ∀ t ≥ 0, x t ∈ D) {M a t v w : ℝ} (speed : ∀ r ≥ 0, |F (x r)| ≤ M)
    (hw : w ∈ D) (slow : |F w| ≤ M) (step : w - v = F w * h)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ a+h) (prev : |v - x a| ≤ h*M) :
    |v + (t-a)*F w - x t| ≤ h*M := by
  obtain ⟨c, hc, eq⟩ := secant ode ha hat
  obtain ⟨d, hd, rest⟩ := secant ode (ha.trans hc.1) hc.2
  have sm := speed d (ha.trans (hc.1.trans hd.1))
  have rem : |x t - x c| ≤ (t-a)*M := by
    rw [rest, add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc.2)]
    exact mul_le_mul (sub_le_sub_left hc.1 t)
      sm (abs_nonneg _) (sub_nonneg.mpr hat)
  have last : |v + (t-a)*F w - w| ≤ (h-(t-a))*M := by
    rw [show v + (t-a)*F w - w = (h-(t-a))*(-F w) by linarith,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ h-(t-a)), abs_neg]
    exact mul_le_mul_of_nonneg_left slow (by linarith)
  obtain ⟨l₁, u₁⟩ := abs_le.mp prev
  obtain ⟨l₂, u₂⟩ := abs_le.mp rem
  obtain ⟨l₃, u₃⟩ := abs_le.mp last
  apply abs_le.mpr
  constructor
  · rcases le_or_gt (F (x c)) (F w) with le | lt
    · linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hat)]
    · linarith [anti.reflect_lt hw (inside c (ha.trans hc.1)) lt]
  · rcases le_or_gt (F w) (F (x c)) with le | lt
    · linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hat)]
    · linarith [anti.reflect_lt (inside c (ha.trans hc.1)) hw lt]

/-- Uniform first-order bound for scalar implicit Euler with a decreasing
field and speed bounded by the initial speed along the exact solution. -/
theorem euler_error (anti : AntitoneOn F D) (hh : 0 < h)
    (ode : ∀ t ≥ 0, HasDerivAt x (F (x t)) t) (inside : ∀ t ≥ 0, x t ∈ D)
    (speed : ∀ t ≥ 0, |F (x t)| ≤ |F (u 0)|) (init : u 0 = x 0)
    (ok : ∀ n, u n ∈ D) (step : ∀ n, (u (n+1) - u n) / h = F (u (n+1)))
    {t : ℝ} (ht : 0 ≤ t) :
    |interpolate u h t - x t| ≤ h * |F (u 0)| := by
  have move (n : ℕ) := (div_eq_iff hh.ne').mp (step n)
  have slow := discrete_speed anti hh ok step
  have grid (n : ℕ) : |u n - x (n*h)| ≤ h * |F (u 0)| := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, init, sub_self, abs_zero]; positivity
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have atEnd := segment anti ode inside speed (ok (n+1)) (slow (n+1)) (move n)
        (by positivity : 0 ≤ (n:ℝ)*h) (le_add_of_nonneg_right hh.le) le_rfl ih
      rw [add_sub_cancel_left, mul_comm h, ← move n, add_sub_cancel] at atEnd
      exact atEnd
  let n := ⌊t / h⌋₊
  obtain ⟨lo, hi⟩ := grid_bounds hh ht
  unfold interpolate
  dsimp only
  rw [step]
  exact segment anti ode inside speed (ok (n+1)) (slow (n+1)) (move n)
    (by positivity) lo hi (grid n)

end Euler

def means (a σ h : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => nextMean (means a σ h n) σ h

def scales (b σ h : ℝ) : ℕ → ℝ
  | 0 => b
  | n+1 => nextScale (scales b σ h n) σ h

def meanCurve (a σ t : ℝ) := a * Real.exp (-t / σ^2)

def varianceCurve (b σ t : ℝ) := σ^2 + (b^2 - σ^2) * Real.exp (-2*t / σ^2)

def scaleCurve (b σ t : ℝ) := Real.sqrt (varianceCurve b σ t)

def meanApprox (a σ h : ℝ) := interpolate (means a σ h) h

def scaleApprox (b σ h : ℝ) := interpolate (scales b σ h) h

variable {b σ h t : ℝ}

theorem scales_pos (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (n : ℕ) :
    0 < scales b σ h n := by
  induction n with
  | zero => exact hb
  | succ n ih => exact nextScale_pos ih hσ hh

/-- Each pair of iterates gives the unique minimizer from theorem 22.6. -/
theorem iterates_minimize (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (n : ℕ) :
    let A := energy (means a σ h n) (scales b σ h n) σ h
    let g := normal (means a σ h (n+1)) (scales b σ h (n+1))
    g ∈ domain ∧ IsMinOn A domain g ∧ ∀ q ∈ domain, IsMinOn A domain q → q = g :=
  exact_step _ (scales_pos hb hσ hh n) hσ hh

theorem mean_deriv (a σ t : ℝ) :
    HasDerivAt (meanCurve a σ) (-meanCurve a σ t / σ^2) t := by
  have d := (((hasDerivAt_id' t).neg.div_const (σ^2)).exp).const_mul a
  apply d.congr_deriv
  simp only [meanCurve, Pi.neg_apply]
  ring

theorem mean_error (a : ℝ) (hσ : 0 < σ) (hh : 0 < h) (ht : 0 ≤ t) :
    |meanApprox a σ h t - meanCurve a σ t| ≤ h * |-a / σ^2| := by
  refine euler_error (F := fun m => -m / σ^2) (D := univ) (u := means a σ h)
    (fun _ _ _ _ le => div_le_div_of_nonneg_right (neg_le_neg le) (sq_nonneg _))
    hh (fun r _ => mean_deriv a σ r) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ => mem_univ _) (fun n => (implicit_euler (means a σ h n) hσ hσ hh).1) ht
  · intro r hr
    simp only [meanCurve, means, abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
        (sq_nonneg _)))) (abs_nonneg _)
  · simp [meanCurve, means]

/-- The exact standard deviation stays between its initial value
and the equilibrium, even for arbitrarily large times. -/
theorem scale_between (hb : 0 < b) (hσ : 0 < σ) (ht : 0 ≤ t) :
    (b ≤ scaleCurve b σ t ∧ scaleCurve b σ t ≤ σ) ∨
    (σ ≤ scaleCurve b σ t ∧ scaleCurve b σ t ≤ b) := by
  let z := Real.exp (-2*t / σ^2)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hz' : z ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have lift (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (lo : x^2 ≤ σ^2 + (b^2-σ^2)*z) (hi : σ^2 + (b^2-σ^2)*z ≤ y^2) :
      x ≤ scaleCurve b σ t ∧ scaleCurve b σ t ≤ y := by
    exact ⟨(Real.sqrt_sq hx.le).symm.le.trans (Real.sqrt_le_sqrt lo),
      (Real.sqrt_le_sqrt hi).trans (Real.sqrt_sq hy.le).le⟩
  rcases le_total b σ with le | le
  · have h : 0 ≤ σ^2-b^2 := by nlinarith
    left
    refine lift b σ hb hσ ?_ ?_
    · linarith [mul_nonneg h (sub_nonneg.mpr hz')]
    · linarith [mul_nonneg h hz]
  · have h : 0 ≤ b^2-σ^2 := by nlinarith
    right
    refine lift σ b hσ hb ?_ ?_
    · linarith [mul_nonneg h hz]
    · linarith [mul_nonneg h (sub_nonneg.mpr hz')]

theorem scale_pos (hb : 0 < b) (hσ : 0 < σ) (ht : 0 ≤ t) :
    0 < scaleCurve b σ t :=
  (scale_between hb hσ ht).elim (fun h => hb.trans_le h.1) (fun h => hσ.trans_le h.1)

theorem scale_sq (hb : 0 < b) (hσ : 0 < σ) (ht : 0 ≤ t) :
    scaleCurve b σ t ^ 2 = varianceCurve b σ t :=
  Real.sq_sqrt (Real.sqrt_pos.mp (scale_pos hb hσ ht)).le

def scaleField (σ v : ℝ) := 1/v - v/σ^2

theorem scale_antitone (σ : ℝ) : AntitoneOn (scaleField σ) (Ioi 0) := by
  intro x hx y _ le
  exact sub_le_sub (one_div_le_one_div_of_le hx le)
    (div_le_div_of_nonneg_right le (sq_nonneg _))

private theorem equilibrium (hσ : 0 < σ) : scaleField σ σ = 0 := by
  unfold scaleField
  field_simp
  ring

theorem scale_deriv (hb : 0 < b) (hσ : 0 < σ) (ht : 0 ≤ t) :
    HasDerivAt (scaleCurve b σ) (scaleField σ (scaleCurve b σ t)) t := by
  have dv : HasDerivAt (varianceCurve b σ) (2 * (1 - varianceCurve b σ t / σ^2)) t := by
    have d := (((((hasDerivAt_id' t).const_mul (-2)).div_const (σ^2)).exp).const_mul
      (b^2 - σ^2)).const_add (σ^2)
    apply d.congr_deriv
    unfold varianceCurve
    field_simp
    ring
  have hp := scale_pos hb hσ ht
  apply (dv.sqrt (Real.sqrt_pos.mp hp).ne').congr_deriv
  change 2 * (1 - varianceCurve b σ t / σ^2) / (2 * scaleCurve b σ t) = _
  rw [← scale_sq hb hσ ht, scaleField]
  field_simp

theorem scale_error (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (ht : 0 ≤ t) :
    |scaleApprox b σ h t - scaleCurve b σ t| ≤ h * |1/b - b/σ^2| := by
  refine euler_error (scale_antitone σ) (u := scales b σ h) hh
    (fun _ hr => scale_deriv hb hσ hr) (fun _ hr => scale_pos hb hσ hr) ?_ ?_
    (scales_pos hb hσ hh) (fun n => (implicit_euler 0 (scales_pos hb hσ hh n) hσ hh).2) ht
  · intro r hr
    have hp : scaleCurve b σ r ∈ Ioi 0 := scale_pos hb hσ hr
    have eq := equilibrium hσ
    change |scaleField σ (scaleCurve b σ r)| ≤ |scaleField σ b|
    rcases scale_between hb hσ hr with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · rw [abs_of_nonneg (eq.symm.le.trans (scale_antitone σ hp hσ hi))]
      exact (scale_antitone σ hb hp lo).trans (le_abs_self _)
    · rw [abs_of_nonpos ((scale_antitone σ hσ hp lo).trans eq.le)]
      exact (neg_le_neg (scale_antitone σ hp hb hi)).trans (neg_le_abs _)
  · simp [scales, scaleCurve, varianceCurve, Real.sqrt_sq hb.le]

theorem interpolate_node (u : ℕ → ℝ) (hh : 0 < h) (n : ℕ) :
    interpolate u h (n*h) = u n := by
  simp [interpolate, mul_div_cancel_right₀ _ hh.ne']

theorem scales_bounds (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (n : ℕ) :
    scales b σ h n ∈ Icc (min b σ) (max b σ) := by
  induction n with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ n ih =>
    have pos : scales b σ h (n+1) ∈ Ioi 0 := scales_pos hb hσ hh _
    have move : scales b σ h (n+1) - scales b σ h n =
        scaleField σ (scales b σ h (n+1)) * h :=
      (div_eq_iff hh.ne').mp (implicit_euler 0 (scales_pos hb hσ hh n) hσ hh).2
    have eq := equilibrium hσ
    rcases le_total (scales b σ h (n+1)) σ with lo | hi
    · have nn := mul_nonneg (eq.symm.le.trans (scale_antitone σ pos hσ lo)) hh.le
      exact ⟨ih.1.trans (sub_nonneg.mp (move.symm ▸ nn)), lo.trans (le_max_right _ _)⟩
    · have np := mul_nonpos_of_nonpos_of_nonneg ((scale_antitone σ hσ pos hi).trans eq.le) hh.le
      exact ⟨(min_le_right _ _).trans hi, (sub_nonpos.mp (move.symm ▸ np)).trans ih.2⟩

theorem scaleApprox_bounds (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (ht : 0 ≤ t) :
    scaleApprox b σ h t ∈ Icc (min b σ) (max b σ) := by
  let n := ⌊t / h⌋₊
  let r := (t - n*h)/h
  obtain ⟨lo, hi⟩ := grid_bounds hh ht
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr lo) hh.le
  have hr' : r ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
  have convex := convex_Icc (𝕜 := ℝ) (min b σ) (max b σ)
  have mem := convex (scales_bounds hb hσ hh n) (scales_bounds hb hσ hh (n+1))
    (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
  convert mem using 1
  simp only [scaleApprox, interpolate, smul_eq_mul, r, n]
  ring

/-- Control the variance by squaring the affine scale interpolant. -/
theorem variance_error (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) (ht : 0 ≤ t) :
    |scaleApprox b σ h t ^ 2 - varianceCurve b σ t| ≤
      h * (|1/b - b/σ^2| * (2 * max b σ)) := by
  obtain ⟨lo, hi⟩ := scaleApprox_bounds hb hσ hh ht
  have hp := (lt_min hb hσ).trans_le lo
  have ep := scale_pos hb hσ ht
  have upper : scaleCurve b σ t ≤ max b σ :=
    (scale_between hb hσ ht).elim (fun p => p.2.trans (le_max_right _ _))
      (fun p => p.2.trans (le_max_left _ _))
  rw [← scale_sq hb hσ ht, sq_sub_sq, abs_mul, abs_of_pos (add_pos hp ep), mul_comm (_ + _), ← mul_assoc]
  exact mul_le_mul (scale_error hb hσ hh ht) (by linarith) (add_pos hp ep).le (by positivity)

private theorem uniform_of_bound {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}
    (bound : ∀ h > 0, ∀ t ≥ 0, |f h t - g t| ≤ h*C) :
    TendstoUniformlyOn f g (𝓝[>] 0) (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have lim : Tendsto (fun h : ℝ => h*C) (𝓝[>] 0) (𝓝 0) := by
    have idlim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using idlim.mul_const C
  filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds hε)] with h hh small
  intro t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (bound h hh t ht) small

/-- Uniform convergence of the two affine interpolants and the resulting
variance on the whole nonnegative time axis. -/
theorem uniform_limit (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) :
    TendstoUniformlyOn (meanApprox a σ) (meanCurve a σ) (𝓝[>] 0) (Ici 0) ∧
    TendstoUniformlyOn (scaleApprox b σ) (scaleCurve b σ) (𝓝[>] 0) (Ici 0) ∧
    TendstoUniformlyOn (fun h t => scaleApprox b σ h t ^ 2)
      (varianceCurve b σ) (𝓝[>] 0) (Ici 0) :=
  ⟨uniform_of_bound (fun _ hh _ ht => mean_error a hσ hh ht),
   uniform_of_bound (fun _ hh _ ht => scale_error hb hσ hh ht),
   uniform_of_bound (fun _ hh _ ht => variance_error hb hσ hh ht)⟩

/-- Corollary 22.7, with the explicit limiting curves on every fixed horizon. -/
theorem fixed_horizon (a T : ℝ) (hb : 0 < b) (hσ : 0 < σ) :
    TendstoUniformlyOn (meanApprox a σ) (fun t => a * Real.exp (-t / σ^2))
      (𝓝[>] 0) (Icc 0 T) ∧
    TendstoUniformlyOn (scaleApprox b σ)
      (fun t => Real.sqrt (σ^2 + (b^2 - σ^2) * Real.exp (-2*t / σ^2)))
      (𝓝[>] 0) (Icc 0 T) ∧
    TendstoUniformlyOn (fun h t => scaleApprox b σ h t ^ 2)
      (fun t => σ^2 + (b^2 - σ^2) * Real.exp (-2*t / σ^2))
      (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨hm, hs, hv⟩ := uniform_limit a hb hσ
  exact ⟨hm.mono Icc_subset_Ici_self, hs.mono Icc_subset_Ici_self, hv.mono Icc_subset_Ici_self⟩

end TST.GaussianJKO
