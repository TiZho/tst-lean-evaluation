module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.Adapted
public import TST.Langevin
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Set Function Filter
open scoped NNReal Topology

variable {d : ℕ} {b : Space d → Space d} {K : ℝ≥0}

/-- Picard iteration on continuous paths over a compact time interval, with the
factorial estimate allowing arbitrarily long intervals. -/
theorem exists_on_horizon (lip : LipschitzWith K b) (x₀ : Space d)
    {w : ℝ → Space d} (cw : Continuous w) {T : ℝ} (hT : 0 ≤ T) :
    ∃ X : ℝ → Space d, Continuous X ∧ ∀ t ∈ Icc 0 T,
      X t = (x₀ + ∫ s in 0..t, b (X s)) + w t := by
  let Paths := C(Icc 0 T, Space d)
  let extP (X : Paths) (s : ℝ) := X (projIcc 0 T hT s)
  have ce (X : Paths) : Continuous (extP X) := X.continuous.comp continuous_projIcc
  have primitive (X : Paths) : Continuous (fun t : ℝ => ∫ s in 0..t, b (extP X s)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((lip.continuous.comp (ce X)).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  let F (X : Paths) : Paths :=
    ⟨fun t => (x₀ + ∫ s in 0..t.val, b (extP X s)) + w t,
      (continuous_const.add ((primitive X).comp continuous_subtype_val)).add
        (cw.comp continuous_subtype_val)⟩
  have bound (X Y : Paths) (n : ℕ) (t : Icc 0 T) :
      dist (F^[n] X t) (F^[n] Y t) ≤
        (K : ℝ)^n * t.val^n / n.factorial * dist X Y := by
    induction n generalizing t with
    | zero => simpa using ContinuousMap.dist_apply_le_dist (f := X) (g := Y) t
    | succ n ih =>
      let U := F^[n] X
      let V := F^[n] Y
      rw [iterate_succ_apply', iterate_succ_apply']
      change dist ((x₀ + _) + w t) ((x₀ + _) + w t) ≤ _
      have integ (Q : Paths) : IntervalIntegrable (fun s => b (extP Q s)) volume 0 t.val :=
        (lip.continuous.comp (ce Q)).intervalIntegrable _ _
      rw [dist_add_right, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
        (integ U) (integ V)]
      let c := (K : ℝ)^(n+1) / n.factorial * dist X Y
      calc
        _ ≤ ∫ s in 0..t.val, c * s^n := by
          apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _ (by
            apply Continuous.intervalIntegrable; fun_prop)
          apply Filter.Eventually.of_forall
          intro s hs
          let u : Icc 0 T := ⟨s, hs.1.le, hs.2.trans t.property.2⟩
          rw [← dist_eq_norm]
          calc
            _ ≤ K * dist (extP U s) (extP V s) := lip.dist_le_mul _ _
            _ = K * dist (U u) (V u) := by simp [extP, projIcc_of_mem hT u.property, u]
            _ ≤ K * _ := mul_le_mul_of_nonneg_left (ih u) K.coe_nonneg
            _ = _ := by dsimp [c,u]; rw [pow_succ]; ring
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
            sub_zero, Nat.factorial_succ]
          push_cast
          dsimp [c]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * T)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  let C : ℝ≥0 := ⟨((K : ℝ) * T)^n / n.factorial, by positivity⟩
  have contraction : ContractingWith C (F^[n]) := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    apply (ContinuousMap.dist_le (mul_nonneg C.coe_nonneg dist_nonneg)).mpr
    intro t
    apply (bound X Y n t).trans
    change _ ≤ ((K : ℝ) * T)^n / n.factorial * dist X Y
    rw [mul_pow]
    gcongr <;> first | exact t.property.1 | exact t.property.2
  let X := contraction.fixedPoint (F^[n])
  have fixed : F X = X := contraction.isFixedPt_fixedPoint_iterate
  refine ⟨extP X, ce X, fun t ht => ?_⟩
  change X (projIcc 0 T hT t) = _
  rw [projIcc_of_mem hT ht]
  exact (congrArg (fun Q : Paths => Q ⟨t, ht⟩) fixed).symm

/-- Solutions agree up to T when both initial data and both driving paths
agree up to T. This expresses causality before any choice of probability space. -/
theorem prefix_unique (lip : LipschitzWith K b) {x₀ : Space d}
    {X Y w v : ℝ → Space d} {T : ℝ} (cx : Continuous X) (cy : Continuous Y)
    (hx : ∀ t ∈ Icc 0 T, X t = (x₀ + ∫ s in 0..t, b (X s)) + w t)
    (hy : ∀ t ∈ Icc 0 T, Y t = (x₀ + ∫ s in 0..t, b (Y s)) + v t)
    (noise : EqOn w v (Icc 0 T)) : EqOn X Y (Icc 0 T) := by
  intro t ht
  have est := synchronous_stability lip cx cy hx
    (fun s hs => (hy s hs).trans (by rw [noise hs])) t ht
  simpa using est

/-- A single continuous path solves the additive equation on the whole
nonnegative time axis. Values before zero are extended constantly. -/
theorem exists_global_path (lip : LipschitzWith K b) (x₀ : Space d)
    {w : ℝ → Space d} (cw : Continuous w) :
    ∃ X : ℝ → Space d, Continuous X ∧ ∀ t, 0 ≤ t →
      X t = (x₀ + ∫ s in 0..t, b (X s)) + w t := by
  choose F cf sol using fun T : ℝ≥0 => exists_on_horizon lip x₀ cw T.coe_nonneg
  let time (t : ℝ) : ℝ≥0 := Real.toNNReal t
  let X (t : ℝ) := F (time t) (time t)
  have agree (t : ℝ) (N : ℝ≥0) (ht : time t ≤ N) : X t = F N (time t) := by
    apply prefix_unique lip (cf (time t)) (cf N) (sol (time t))
      (fun s hs => sol N s ⟨hs.1, hs.2.trans ht⟩) (fun _ _ => rfl)
    exact ⟨(time t).coe_nonneg, le_rfl⟩
  have ct : Continuous (fun t : ℝ => ((time t : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  refine ⟨X, continuous_iff_continuousAt.mpr (fun t => ?_), fun t ht => ?_⟩
  · let N := time t + 1
    have lt : ((time t : ℝ≥0) : ℝ) < (N : ℝ) := by simp [N]
    apply (continuousAt_congr (g := fun s => F N (time s)) _).mpr ((cf N).comp ct).continuousAt
    filter_upwards [ct.continuousAt.eventually_lt continuousAt_const lt] with s hs
    exact agree s N hs.le
  · let N := time t
    have endpt : (N : ℝ) = t := Real.coe_toNNReal t ht
    have eq (s : ℝ) (hs : s ∈ Icc 0 t) : X s = F N s := by
      have es : ((time s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
      rw [← es]
      simpa only [Real.toNNReal_coe, time, es] using
        agree s N (show time s ≤ N by exact_mod_cast (es.trans_le (hs.2.trans_eq endpt.symm)))
    rw [eq t ⟨ht, le_rfl⟩, sol N t ⟨ht,endpt.ge⟩]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg b (eq s (uIcc_of_le ht ▸ hs)).symm

/-- Dependence on the entire additive input, including the initial value.
Only the sup distance on the observed time interval enters the estimate. -/
theorem input_stability (lip : LipschitzWith K b) {X Y u v : ℝ → Space d}
    {T ε : ℝ} (cx : Continuous X) (cy : Continuous Y)
    (hx : ∀ t ∈ Icc 0 T, X t = (∫ s in 0..t, b (X s)) + u t)
    (hy : ∀ t ∈ Icc 0 T, Y t = (∫ s in 0..t, b (Y s)) + v t)
    (diff : ∀ t ∈ Icc 0 T, dist (u t) (v t) ≤ ε) (t : ℝ) (ht : t ∈ Icc 0 T) :
    dist (X t) (Y t) ≤ Real.exp (K * t) * ε := by
  let f (z : ℝ) := ∫ s in 0..z, b (X s) - b (Y s)
  have df (s) : HasDerivAt f (b (X s) - b (Y s)) s :=
    (((lip.continuous.comp cx).sub (lip.continuous.comp cy)).integral_hasStrictDerivAt 0 s).hasDerivAt
  have bound (z : ℝ) (hz : z ∈ Icc 0 T) : dist (X z) (Y z) ≤ ‖f z‖ + ε := by
    have e := dist_add_add_le (∫ s in 0..z, b (X s)) (u z) (∫ s in 0..z, b (Y s)) (v z)
    rw [← hx z hz, ← hy z hz, dist_eq_norm (∫ s in 0..z, b (X s))] at e
    unfold f
    rw [intervalIntegral.integral_sub (f := fun s => b (X s)) (g := fun s => b (Y s)) ((lip.continuous.comp cx).intervalIntegrable _ _)
      ((lip.continuous.comp cy).intervalIntegrable _ _)]
    exact e.trans (add_le_add_right (diff z hz) _)
  have est := norm_le_gronwallBound_of_norm_deriv_right_le
    ((continuous_iff_continuousAt.mpr fun s => (df s).continuousAt).continuousOn)
    (fun s _ => (df s).hasDerivWithinAt) (δ := 0) (by simp [f])
    (K := (K : ℝ)) (ε := K * ε) (fun s hs => by
      rw [← dist_eq_norm, ← mul_add]
      exact (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (bound s (Ico_subset_Icc_self hs)) K.coe_nonneg))
    t ht
  apply (bound t ht).trans
  apply (add_le_add_left est ε).trans
  rw [sub_zero]
  by_cases hk : (K : ℝ) = 0
  · simp [hk, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hk]
    field_simp
    ring_nf
    exact le_rfl

/-- A fixed choice of the solution driven by the continuous input u. Its value
at nonnegative times is independent of choices by prefix uniqueness. -/
def solutionPath (lip : LipschitzWith K b) (u : C(ℝ, Space d)) : ℝ → Space d :=
  (exists_global_path lip 0 u.continuous).choose

theorem solutionPath_spec (lip : LipschitzWith K b) (u : C(ℝ, Space d)) :
    Continuous (solutionPath lip u) ∧ ∀ t, 0 ≤ t →
      solutionPath lip u t = (∫ s in 0..t, b (solutionPath lip u s)) + u t := by
  simpa only [solutionPath, zero_add] using (exists_global_path lip 0 u.continuous).choose_spec

private def extendInput (T : ℝ≥0) (u : C(Icc 0 (T : ℝ), Space d)) : C(ℝ, Space d) :=
  ⟨fun s => u (projIcc 0 (T : ℝ) T.coe_nonneg s), u.continuous.comp continuous_projIcc⟩

private def endpoint (lip : LipschitzWith K b) (T : ℝ≥0) (u : C(Icc 0 (T : ℝ), Space d)) :=
  solutionPath lip (extendInput T u) T

private theorem endpoint_continuous (lip : LipschitzWith K b) (T : ℝ≥0) :
    Continuous (endpoint lip T) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (Real.exp (K * (T : ℝ))))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hu := solutionPath_spec lip (extendInput T u)
  have hv := solutionPath_spec lip (extendInput T v)
  exact input_stability lip hu.1 hv.1 (fun s hs => hu.2 s hs.1)
    (fun s hs => hv.2 s hs.1) (fun s _ => ContinuousMap.dist_apply_le_dist
      (f := u) (g := v) (projIcc 0 (T : ℝ) T.coe_nonneg s)) T ⟨T.coe_nonneg, le_rfl⟩

/-- An adapted continuous additive input gives an adapted global solution on
the same filtered space. The input may include a random initial condition. -/
theorem solutionPath_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    (fil : Filtration ℝ≥0 m) (lip : LipschitzWith K b) (u : Ω → C(ℝ, Space d))
    (hu : Adapted fil (fun t ω => u ω (t : ℝ))) :
    Adapted fil (fun t ω => solutionPath lip (u ω) (t : ℝ)) := by
  intro T
  let : MeasurableSpace Ω := fil T
  let past (ω : Ω) : C(Icc 0 (T : ℝ), Space d) :=
    ⟨fun s => u ω s, (u ω).continuous.comp continuous_subtype_val⟩
  have hm : Measurable[fil T] past := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (hu ⟨s.val,s.property.1⟩).mono (fil.mono (show (⟨s.val,s.property.1⟩ : ℝ≥0) ≤ T from s.property.2)) le_rfl
  have he (ω : Ω) : solutionPath lip (u ω) T = endpoint lip T (past ω) := by
    have X := solutionPath_spec lip (u ω)
    have Y := solutionPath_spec lip (extendInput T (past ω))
    have est := input_stability lip X.1 Y.1 (fun s hs => X.2 s hs.1)
      (fun s hs => Y.2 s hs.1) (ε := 0) (fun s hs => by
        simp [extendInput, past, projIcc_of_mem T.coe_nonneg hs]) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    simpa [endpoint] using est
  change Measurable (fun ω => solutionPath lip (u ω) T)
  simp_rw [he]
  exact (endpoint_continuous lip T).measurable.comp hm

/-- Constant-diffusion Langevin equation in additive integral form. A continuous
adapted driver starting at zero includes a continuous version of Brownian motion. -/
theorem exists_adapted_langevin {Ω : Type*} {m : MeasurableSpace Ω}
    (fil : Filtration ℝ≥0 m) (J R σ : Space d →L[ℝ] Space d)
    {grad : Space d → Space d} (lip : LipschitzWith K grad)
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W)
    (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0) :
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧
      (∀ ω, X ω 0 = ξ ω) ∧ ∀ ω (t : ℝ≥0),
        X ω t = (ξ ω + ∫ s in 0..(t : ℝ), (J - R) (grad (X ω s))) + σ (W t ω) := by
  let u (ω : Ω) : C(ℝ, Space d) :=
    ⟨fun s => ξ ω + σ (W s.toNNReal ω),
      continuous_const.add (σ.continuous.comp ((cw ω).comp continuous_real_toNNReal))⟩
  have ua : Adapted fil (fun t ω => u ω (t : ℝ)) := by
    intro t
    simpa [u, Pi.add_def, Function.comp_def] using (init.mono (fil.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl).add
      (σ.continuous.measurable.comp (ad t))
  have L := drift_lipschitz J R lip
  let X (ω : Ω) : C(ℝ, Space d) :=
    ⟨solutionPath L (u ω), (solutionPath_spec L (u ω)).1⟩
  refine ⟨X, solutionPath_adapted fil L u ua, ?_, ?_⟩
  · intro ω
    simpa [X, u, w₀] using (solutionPath_spec L (u ω)).2 0 le_rfl
  · intro ω t
    have eq := (solutionPath_spec L (u ω)).2 t t.coe_nonneg
    change solutionPath L (u ω) t = (ξ ω + _) + _
    rw [add_comm (ξ ω) (∫ s in 0..(t : ℝ), (J - R) (grad (X ω s))), add_assoc]
    simpa only [X, u, ContinuousMap.coe_mk, Real.toNNReal_coe] using eq

end TST.Langevin
