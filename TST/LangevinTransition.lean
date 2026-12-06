module

public import TST.LangevinExpectation

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Filter Set Topology
open scoped NNReal
variable {d : ℕ} {b : Space d → Space d} {K : ℝ≥0} (hb : LipschitzWith K b)

private theorem continuous_of_endpoint_bound (X : Space d → ℝ → Space d)
    (time : ∀ x, Continuous (X x))
    (space : ∀ x y (t : ℝ≥0), dist (X x t) (X y t) ≤ Real.exp (K*(t : ℝ))*dist x y) :
    Continuous (fun p : ℝ≥0 × Space d => X p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ct : Continuous (fun q : ℝ≥0 × Space d => X p.2 q.1) :=
    (time p.2).comp (NNReal.continuous_coe.comp continuous_fst)
  let bound (q : ℝ≥0 × Space d) := Real.exp (K*(q.1 : ℝ)) * dist q.2 p.2 + dist (X p.2 q.1) (X p.2 p.1)
  have cb : Continuous bound :=
    ((Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst))).mul
      (continuous_snd.dist continuous_const)).add (ct.dist continuous_const)
  apply squeeze_zero (g := bound) (fun _ => dist_nonneg) (fun q =>
    (dist_triangle (X q.2 q.1) (X p.2 q.1) (X p.2 p.1)).trans
      (add_le_add_left (space q.2 p.2 q.1) _))
  have limit := cb.tendsto p
  have zero : bound p = 0 := by simp [bound]
  rw [zero] at limit
  exact limit

theorem drivenPath_continuous_time_state (w : C(ℝ, Space d)) :
    Continuous (fun p : ℝ≥0 × Space d => drivenPath hb w p.2 p.1) :=
  continuous_of_endpoint_bound (drivenPath hb w) (fun x => (drivenPath_spec hb w x).1)
    (drivenPath_dist hb w)

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fil : Filtration ℝ≥0 m} (z : Ω → C(ℝ, Space d))
    (ad : Adapted fil (fun t ω => z ω (t : ℝ)))

include ad in
theorem expectedTest_joint {f : Space d → ℝ} (hf : Continuous f) {M : ℝ} (hm : ∀ x, |f x| ≤ M) :
    Continuous (fun p : ℝ≥0 × Space d => expectedTest P hb z f p.1 p.2) := by
  apply continuous_of_dominated (bound := fun _ => M)
  · intro p
    exact (hf.measurable.comp ((driven_adapted hb z ad p.2).measurable (i := p.1))).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hm _
  · exact integrable_const _
  · exact ae_of_all _ fun ω => hf.comp (drivenPath_continuous_time_state hb (z ω))

/-- Transition restricted to a compact family of starting states, with its uniform norm. -/
def compactTransition {D : Type*} [TopologicalSpace D] (a : C(D, Space d))
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (s : ℝ) : C(D, ℝ) :=
  ⟨_, (expectedTest_joint hb P z ad hf (hc.exists_bound_of_continuous hf).choose_spec).comp
    (continuous_const.prodMk a.continuous : Continuous (fun y => (s.toNNReal, a y)))⟩

theorem compactTransition_continuous {D : Type*} [TopologicalSpace D] (a : C(D, Space d))
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (compactTransition hb P z ad a hf hc) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (expectedTest_joint hb P z ad hf (hc.exists_bound_of_continuous hf).choose_spec).comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk (a.continuous.comp continuous_snd))

/-- Dynkin's integral identity lifts to a time derivative in the uniform norm on
every compact family of initial states. -/
theorem compactTransition_derivative {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (a : C(D, Space d)) {L : (Space d → ℝ) → Space d → ℝ} {T : ℝ}
    (fw : ∀ y, WeakForward L T (fun s => P.map (fun ω => drivenPath hb (z ω) (a y) s)))
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (cg : Continuous (L f)) (sg : HasCompactSupport (L f)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (compactTransition hb P z ad a hf.continuous hc)
      (compactTransition hb P z ad a cg sg t) (Icc 0 T) t := by
  let U := compactTransition hb P z ad a hf.continuous hc
  let V := compactTransition hb P z ad a cg sg
  have cv : Continuous V := compactTransition_continuous hb P z ad a cg sg
  have transfer {g : Space d → ℝ} (c : Continuous g) (y : D) (s : ℝ) (hs : 0 ≤ s) :
      (∫ v, g v ∂P.map (fun ω => drivenPath hb (z ω) (a y) s)) = expectedTest P hb z g s.toNNReal (a y) := by
    have mx := (driven_adapted hb z ad (a y)).measurable (i := s.toNNReal)
    rw [Real.coe_toNNReal s hs] at mx
    unfold expectedTest
    rw [Real.coe_toNNReal s hs, integral_map mx.aemeasurable c.aestronglyMeasurable]
  have eq (s : ℝ) (hs : s ∈ Icc 0 T) : U s = U 0 + ∫ r in 0..s, V r := by
    ext y
    have e := (((fw y s hs).2.2 f hf hc).2)
    rw [transfer hf.continuous y s hs.1, transfer hf.continuous y 0 le_rfl] at e
    have ev := (ContinuousMap.evalCLM ℝ y).intervalIntegral_comp_comm (cv.intervalIntegrable (μ := volume) 0 s)
    change U s y = U 0 y + (∫ r in 0..s, V r) y
    change (∫ r in 0..s, V r y) = (∫ r in 0..s, V r) y at ev
    rw [← ev]
    refine e.trans (congrArg (_ + ·) (intervalIntegral.integral_congr fun r hr => ?_))
    exact transfer cg y r ((uIcc_of_le hs.1 ▸ hr : r ∈ Icc 0 s).1)
  exact ((cv.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (U 0)).hasDerivWithinAt.congr eq (eq t ht)

end TST.Langevin
