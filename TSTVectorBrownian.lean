module

public import TSTStationary

/-!
# Brownien vectoriel et théorème 16.2

Les coordonnées indépendantes du brownien donnent les lois conjointes nécessaires
à la preuve de dualité. La filtration naturelle du bruit et de la donnée initiale
permet d’appliquer Itô à la solution qui intervient dans le théorème.
-/

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Set Matrix MathFin.FilteredIto.CommonNoise
open scoped NNReal Matrix.Norms.L2Operator MatrixOrder
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem regroup_independent_pairs {ι E F : Type*} [Fintype ι] [MeasurableSpace E] [MeasurableSpace F]
    (a : ι → Ω → E) (b : ι → Ω → F) (ma : ∀ i, Measurable (a i)) (mb : ∀ i, Measurable (b i))
    (rows : iIndepFun (fun i ω => (a i ω, b i ω)) P) (cols : ∀ i, IndepFun (a i) (b i) P) :
    IndepFun (fun ω i => a i ω) (fun ω i => b i ω) P := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E F ι
  let v (ω : Ω) (i : ι) := (a i ω, b i ω)
  have mv : Measurable v := Measurable.of_eval fun i => (ma i).prodMk (mb i)
  have va := (rows.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map
    (fun i => (ma i).aemeasurable)
  have vb := (rows.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_pi_map
    (fun i => (mb i).aemeasurable)
  have mr := rows.map_fun_eq_pi_map (fun i => ((ma i).prodMk (mb i)).aemeasurable)
  have eq (i) := (cols i).map_prod_eq_prod_map_map (ma i).aemeasurable (mb i).aemeasurable
  have probsA (i) : IsProbabilityMeasure (P.map (a i)) := (Measure.isProbabilityMeasure_map_iff (ma i).aemeasurable).mpr inferInstance
  have probsB (i) : IsProbabilityMeasure (P.map (b i)) := (Measure.isProbabilityMeasure_map_iff (mb i).aemeasurable).mpr inferInstance
  apply (indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval ma).aemeasurable
    (Measurable.of_eval mb).aemeasurable).mpr
  change P.map (e ∘ v) = _
  rw [← Measure.map_map e.measurable mv]
  change P.map v = _ at mr
  change P.map (fun ω i => a i ω) = _ at va
  change P.map (fun ω i => b i ω) = _ at vb
  rw [mr, va, vb]
  simp_rw [eq]
  exact (measurePreserving_arrowProdEquivProdArrow E F ι _ _).map_eq

variable (W : ℝ≥0 → Ω → Space d)
private abbrev coords (i : Fin d) (ω : Ω) (s : ℝ≥0) : ℝ := W s ω i
private def futureCoord (h : ℝ≥0) (p : ℝ≥0 → ℝ) (s : ℝ≥0) := p (h+s) - p h
private def pastCoord (h : ℝ≥0) (p : ℝ≥0 → ℝ) (t : Iic h) := p t
private theorem futureCoord_measurable (h : ℝ≥0) : Measurable (futureCoord h) :=
  Measurable.of_eval fun s => (measurable_pi_apply (h+s)).sub (measurable_pi_apply h)
private theorem pastCoord_measurable (h : ℝ≥0) : Measurable (pastCoord h) :=
  Measurable.of_eval fun s => measurable_pi_apply s.val

private theorem coords_measurable (mw : ∀ s, Measurable (W s)) (i : Fin d) : Measurable (coords W i) :=
  Measurable.of_eval fun s => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.measurable.comp (mw s)

/-- Independent standard Brownian coordinate paths give independence of the whole
vector past and whole vector future, and stationarity of the entire future law. -/
theorem vector_increment_laws (mw : ∀ s, Measurable (W s))
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P) (h : ℝ≥0) :
    let past := fun ω (i : Fin d) (s : Iic h) => W s ω i
    let inc := fun ω (i : Fin d) (s : ℝ≥0) => W (h+s) ω i - W h ω i
    IndepFun past inc P ∧ P.map inc = P.map (fun ω (i : Fin d) (s : ℝ≥0) => W s ω i) := by
  let A (i : Fin d) := pastCoord h ∘ coords W i
  let B (i : Fin d) := futureCoord h ∘ coords W i
  have ma i : Measurable (A i) := (pastCoord_measurable h).comp (coords_measurable W mw i)
  have mb i : Measurable (B i) := (futureCoord_measurable h).comp (coords_measurable W mw i)
  constructor
  · apply regroup_independent_pairs A B ma mb
    · exact joint.comp (fun _ p => (pastCoord h p, futureCoord h p))
        (fun _ => (pastCoord_measurable h).prodMk (futureCoord_measurable h))
    · exact fun i => ((bm i).indepFun_shift h).symm
  · have eq (i : Fin d) : P.map (B i) = P.map (coords W i) :=
      (((bm i).shift h).hasLaw_gaussianLimit (mb i).aemeasurable).map_eq.trans
        ((bm i).hasLaw_gaussianLimit (coords_measurable W mw i).aemeasurable).map_eq.symm
    change P.map (fun ω i => B i ω) = P.map (fun ω i => coords W i ω)
    have shifted : iIndepFun B P := joint.comp (fun _ => futureCoord h) (fun _ => futureCoord_measurable h)
    rw [shifted.map_fun_eq_pi_map (fun i => (mb i).aemeasurable),
      joint.map_fun_eq_pi_map (fun i => (coords_measurable W mw i).aemeasurable)]
    simp_rw [eq]

private theorem bundle_measurable {I : Type*} (t : I) :
    Measurable (fun p : Fin d → I → ℝ => WithLp.toLp 2 (fun i => p i t)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.measurable.comp
    (Measurable.of_eval fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))

private theorem pathBorel :
    (inferInstance : MeasurableSpace C(ℝ, Space d)) =
      MeasurableSpace.comap (fun f : C(ℝ, Space d) => (f : ℝ → Space d)) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  exact (MeasurableSpace.comap_process_pi (fun (t : ℝ) (f : C(ℝ, Space d)) => f t)).symm

private def factor (S : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ≥0 → ℝ) (s : ℝ) :=
  toEuclideanCLM (𝕜 := ℝ) S (WithLp.toLp 2 (fun i => p i s.toNNReal))

private lemma factor_measurable (S : Matrix (Fin d) (Fin d) ℝ) : Measurable (factor S) :=
  Measurable.of_eval fun s =>
    (toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp (bundle_measurable s.toNNReal)

omit m in
private lemma factor_future (cw : ∀ ω, Continuous (fun t => W t ω))
    (S : Matrix (Fin d) (Fin d) ℝ) (h : ℝ≥0) (ω : Ω) (s : ℝ) :
    incrementPath h (factoredDriver S W cw ω) s =
      factor S (fun i t => W (h+t) ω i - W h ω i) s := by
  change toEuclideanCLM (𝕜 := ℝ) S (W ((h : ℝ) + max s 0).toNNReal ω) -
    toEuclideanCLM (𝕜 := ℝ) S (W (h : ℝ).toNNReal ω) = _
  have tm : ((h : ℝ) + max s 0).toNNReal = h+s.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (add_nonneg h.coe_nonneg (le_max_right _ _))]
    simp [Real.coe_toNNReal']
  rw [tm, Real.toNNReal_coe, ← map_sub]
  rfl

private theorem past_comap (mw : ∀ s, Measurable (W s)) (h : ℝ≥0) :
    Filtration.natural W (fun s => (mw s).stronglyMeasurable) h ≤
      MeasurableSpace.comap (fun ω (i : Fin d) (s : Iic h) => W s ω i) inferInstance := by
  rw [Filtration.natural_eq_comap]
  let G (p : Fin d → Iic h → ℝ) (t : Iic h) := WithLp.toLp 2 (fun i => p i t)
  have mG : Measurable G := Measurable.of_eval (fun t => bundle_measurable t)
  exact (mG.comp (comap_measurable (fun ω (i : Fin d) (s : Iic h) => W s ω i))).comap_le

private lemma continuous_path_preimage {Y : Type*} [MeasurableSpace Y]
    (F : Y → ℝ → Space d) (mF : Measurable F) (s : Set C(ℝ, Space d)) (hs : MeasurableSet s) :
    ∃ v : Set Y, MeasurableSet v ∧ ∀ (y : Y) (f : C(ℝ, Space d)), (∀ t, f t = F y t) → (f ∈ s ↔ y ∈ v) := by
  obtain ⟨u, hu, rfl⟩ := (pathBorel (d := d)).le s hs
  refine ⟨F ⁻¹' u, mF hu, fun y f eq => ?_⟩
  change (fun t => f t) ∈ u ↔ F y ∈ u
  rw [show (fun t => f t) = F y from funext eq]

set_option maxHeartbeats 600000 in
/-- The factor S preserves the law of future increments. A deterministic-start
solution sees only the natural past even on a larger ambient filtration. -/
theorem factored_restart_laws (mw : ∀ s, Measurable (W s)) (cw : ∀ ω, Continuous (fun t => W t ω))
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P)
    (S : Matrix (Fin d) (Fin d) ℝ) {b : Space d → Space d} {K : ℝ≥0} (hb : LipschitzWith K b)
    (h : ℝ≥0) :
    let z := factoredDriver S W cw
    (∀ x, IndepFun (fun ω => drivenPath hb (z ω) x h) (fun ω => incrementPath h (z ω)) P) ∧
      P.map (fun ω => incrementPath h (z ω)) = P.map z := by
  intro z
  let A (ω : Ω) (i : Fin d) (s : Iic h) := W s ω i
  let B (ω : Ω) (i : Fin d) (s : ℝ≥0) := W (h+s) ω i - W h ω i
  let C₀ (ω : Ω) (i : Fin d) (s : ℝ≥0) := W s ω i
  have mB : Measurable B := Measurable.of_eval fun i => (futureCoord_measurable h).comp (coords_measurable W mw i)
  have mC : Measurable C₀ := Measurable.of_eval (coords_measurable W mw)
  have evalB (ω : Ω) (s : ℝ) : incrementPath h (z ω) s = factor S (B ω) s := factor_future W cw S h ω s
  have evalC (ω : Ω) (s : ℝ) : z ω s = factor S (C₀ ω) s := rfl
  obtain ⟨ind, law⟩ := vector_increment_laws W mw bm joint h
  change IndepFun A B P at ind
  change P.map B = P.map C₀ at law
  let fil := Filtration.natural W (fun s => (mw s).stronglyMeasurable)
  have mInc : Measurable (fun ω => incrementPath h (z ω)) := ContinuousMap.measurable_iff_eval.mpr fun s => by
    simp_rw [evalB]
    exact (measurable_pi_apply s).comp ((factor_measurable S).comp mB)
  have mz : Measurable z := ContinuousMap.measurable_iff_eval.mpr fun s =>
    (toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp (mw s.toNNReal)
  constructor
  · intro x
    have ax := driven_adapted hb z (factoredDriver_adapted fil S W
      (Filtration.stronglyAdapted_natural (fun s => (mw s).stronglyMeasurable)).adapted cw) x h
    apply (IndepFun_iff _ _ _).mpr
    intro u v hu hv
    apply (IndepFun_iff _ _ _).mp ind u v (past_comap W mw h _ (ax.comap_le _ hu))
    obtain ⟨s,hs,rfl⟩ := hv
    obtain ⟨v,hv,eq⟩ := continuous_path_preimage _ (factor_measurable S) s hs
    exact ⟨v, hv, Set.ext fun ω => (eq _ _ (evalB ω)).symm⟩
  · ext s hs
    obtain ⟨v,hv,eq⟩ := continuous_path_preimage _ (factor_measurable S) s hs
    have ib : (fun ω => incrementPath h (z ω)) ⁻¹' s = B ⁻¹' v := Set.ext fun ω => eq _ _ (evalB ω)
    have ic : z ⁻¹' s = C₀ ⁻¹' v := Set.ext fun ω => eq _ _ (evalC ω)
    rw [Measure.map_apply mInc hs, Measure.map_apply mz hs, ib, ic, ← Measure.map_apply mB hv,
      ← Measure.map_apply mC hv, law]

/-- If the initial value is independent of the driver, adjoining it to the past
preserves the independence of future increments. -/
private theorem adjoin_independent {E A B : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    {x : Ω → E} {a : Ω → A} {b : Ω → B} (mx : Measurable x) (ma : Measurable a) (mb : Measurable b)
    (xab : IndepFun x (fun ω => (a ω,b ω)) P) (ab : IndepFun a b P) :
    IndepFun (fun ω => (x ω,a ω)) b P := by
  let e : (E × A) × B ≃ᵐ E × A × B := MeasurableEquiv.prodAssoc
  have xa : IndepFun x a P := xab.comp measurable_id measurable_fst
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map b) := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
  apply (indepFun_iff_map_prod_eq_prod_map_map (mx.prodMk ma).aemeasurable mb.aemeasurable).mpr
  apply (MeasurableEquiv.map_measurableEquiv_injective e)
  rw [Measure.map_map e.measurable ((mx.prodMk ma).prodMk mb),
    xa.map_prod_eq_prod_map_map mx.aemeasurable ma.aemeasurable,
    (measurePreserving_prodAssoc (P.map x) (P.map a) (P.map b)).map_eq]
  change P.map (fun ω => (x ω,a ω,b ω)) = _
  rw [xab.map_prod_eq_prod_map_map mx.aemeasurable (ma.prodMk mb).aemeasurable,
    ab.map_prod_eq_prod_map_map ma.aemeasurable mb.aemeasurable]

private theorem initial_future (mw : ∀ s, Measurable (W s)) {ξ : Ω → Space d} (mx : Measurable ξ)
    (initialNoise : IndepFun ξ (fun ω (i : Fin d) (s : ℝ≥0) => W s ω i) P)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P) (h : ℝ≥0) :
    let fil := Filtration.natural (fun t ω => (ξ ω, W t ω)) (fun t => (mx.prodMk (mw t)).stronglyMeasurable)
    ∀ {f : Ω → ℝ}, Measurable[fil h] f →
      IndepFun f (fun ω (i : Fin d) (s : ℝ≥0) => W (h+s) ω i - W h ω i) P := by
  intro fil f hf
  let A (ω : Ω) (i : Fin d) (s : Iic h) := W s ω i
  let B (ω : Ω) (i : Fin d) (s : ℝ≥0) := W (h+s) ω i - W h ω i
  let U (p : Fin d → ℝ≥0 → ℝ) (i : Fin d) := pastCoord h (p i)
  let V (p : Fin d → ℝ≥0 → ℝ) (i : Fin d) := futureCoord h (p i)
  have mu : Measurable U := Measurable.of_eval fun i => (pastCoord_measurable h).comp (measurable_pi_apply i)
  have mv : Measurable V := Measurable.of_eval fun i => (futureCoord_measurable h).comp (measurable_pi_apply i)
  have mC := Measurable.of_eval (coords_measurable W mw)
  have xab : IndepFun ξ (fun ω => (A ω, B ω)) P := initialNoise.comp measurable_id (mu.prodMk mv)
  have ind := adjoin_independent mx (mu.comp mC) (mv.comp mC) xab (vector_increment_laws W mw bm joint h).1
  let G (p : Space d × (Fin d → Iic h → ℝ)) (s : Iic h) := (p.1, WithLp.toLp 2 (fun i => p.2 i s))
  have mG : Measurable G := Measurable.of_eval fun s => measurable_fst.prodMk ((bundle_measurable s).comp measurable_snd)
  have past : fil h ≤ MeasurableSpace.comap (fun ω => (ξ ω, A ω)) inferInstance := by
    rw [Filtration.natural_eq_comap]
    exact (mG.comp (comap_measurable (fun ω => (ξ ω,A ω)))).comap_le
  apply (IndepFun_iff _ _ _).mpr
  intro u v hu hv
  exact (IndepFun_iff _ _ _).mp ind u v (past _ (hf.comap_le _ hu)) hv

/-- Brownian coordinates in the natural filtration enlarged by an independent
initial state satisfy the scalar and two-channel filtered Itô hypotheses. -/
private theorem natural_brownian_channels (mw : ∀ s, Measurable (W s)) {ξ : Ω → Space d}
    (mx : Measurable ξ) (initialNoise : IndepFun ξ (fun ω (i : Fin d) (s : ℝ≥0) => W s ω i) P)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P) :
    let fil := Filtration.natural (fun t ω => (ξ ω, W t ω)) (fun t => (mx.prodMk (mw t)).stronglyMeasurable)
    (∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P) ∧
    ∀ i j : Fin d, i ≠ j → IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P := by
  intro fil
  have ad := (Filtration.stronglyAdapted_natural (fun t => (mx.prodMk (mw t)).stronglyMeasurable)).adapted
  have ca (i : Fin d) : StronglyAdapted fil (fun s ω => W s ω i) := fun s =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.measurable.comp
      (measurable_snd.comp (ad s))).stronglyMeasurable
  have future := initial_future W mw mx initialNoise bm joint
  constructor
  · intro i
    apply isFilteredPreBrownian_of_indep_shift (bm i) (ca i)
    intro s f hf
    exact (future s hf).comp measurable_id (measurable_pi_apply i)
  · intro i j hij
    refine ⟨bm i, bm j, ca i, ca j, joint.indepFun hij, ?_⟩
    intro s f hf
    exact (future s hf).comp measurable_id ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- Integral equation on nonnegative times for a specified initial state and additive driver. -/
def SolvesLangevin (J R S : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    (ξ : Ω → Space d) (X : Ω → C(ℝ, Space d)) : Prop :=
  ∀ ω (t : ℝ≥0), X ω t = (ξ ω + ∫ s in 0..(t : ℝ), matrixDrift J R H (X ω s)) +
    toEuclideanCLM (𝕜 := ℝ) S (W t ω)

omit m in
theorem SolvesLangevin.unique {J R S : Matrix (Fin d) (Fin d) ℝ} {H : Space d → ℝ}
    {K : ℝ≥0} (lip : LipschitzWith K (gradient H)) {ξ : Ω → Space d}
    {X Y : Ω → C(ℝ, Space d)} (hx : SolvesLangevin W J R S H ξ X) (hy : SolvesLangevin W J R S H ξ Y)
    (ω : Ω) (T : ℝ≥0) : X ω T = Y ω T := by
  let noise (s : ℝ) := toEuclideanCLM (𝕜 := ℝ) S (W s.toNNReal ω)
  have toReal {V : Ω → C(ℝ, Space d)} (sol : SolvesLangevin W J R S H ξ V) :
      ∀ s ∈ Icc 0 (T : ℝ), V ω s = (ξ ω + ∫ r in 0..s, matrixDrift J R H (V ω r)) + noise s := by
    intro s hs
    simpa only [Real.coe_toNNReal s hs.1, noise] using sol ω s.toNNReal
  exact prefix_unique ((toEuclideanCLM (𝕜 := ℝ) (J-R)).lipschitzWith.comp lip)
    (X ω).continuous (Y ω).continuous (toReal hx) (toReal hy) (Set.eqOn_refl _ _) ⟨T.coe_nonneg, le_rfl⟩

private theorem solution_gibbs {J R S : Matrix (Fin d) (Fin d) ℝ} (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    (skew : J.transpose = -J) {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (mw : ∀ s, Measurable (W s)) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P)
    {ξ : Ω → Space d} (mx : Measurable ξ) (initialNoise : IndepFun ξ (fun ω (i : Fin d) (s : ℝ≥0) => W s ω i) P)
    (law : P.map ξ = gibbs H Z) {X : Ω → C(ℝ, Space d)} (sol : SolvesLangevin W J R S H ξ X)
    (t : ℝ≥0) : P.map (fun ω => X ω (t : ℝ)) = gibbs H Z := by
  let fil := Filtration.natural (fun t ω => (ξ ω, W t ω)) (fun t => (mx.prodMk (mw t)).stronglyMeasurable)
  have ap := (Filtration.stronglyAdapted_natural (fun t => (mx.prodMk (mw t)).stronglyMeasurable)).adapted
  have ad : Adapted fil W := fun s => measurable_snd.comp (ap s)
  have init : Measurable[fil 0] ξ := measurable_fst.comp (ap (0 : ℝ≥0))
  obtain ⟨fb, pairs⟩ := natural_brownian_channels W mw mx initialNoise bm joint
  obtain ⟨Y, _, start, eq, forward⟩ := exists_gibbs_started_weak_forward fil J R S cov reg lip hz moment
    ξ init law W ad cw w₀ fb pairs
  have same : (fun ω => X ω (t : ℝ)) = (fun ω => Y ω (t : ℝ)) := funext fun ω =>
    SolvesLangevin.unique W lip sol eq ω t
  rw [same]
  let hb := (toEuclideanCLM (𝕜 := ℝ) (J-R)).lipschitzWith.comp lip
  have restart := factored_restart_laws W mw cw bm joint S hb
  exact gibbs_invariant_of_joint_increments fil J R S cov reg lip hb W ad cw w₀ fb pairs skew hz mass moment t
    (fun h => (restart h).1) (fun h => (restart h).2) (forward _) (by simpa only [start] using law)

/-- The canonical positive square root used by the Langevin equation factors 2R. -/
theorem sqrt_noise_covariance {R : Matrix (Fin d) (Fin d) ℝ} (pos : R.PosSemidef) :
    let S := CFC.sqrt ((2 : ℝ) • R)
    S * S.transpose = (2 : ℝ) • R := by
  intro S
  have sym : S.transpose = S := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg ((2 : ℝ) • R)).isSelfAdjoint.star_eq
  rw [sym]
  exact CFC.sqrt_mul_sqrt_self _ (smul_nonneg (by norm_num) pos.nonneg)

/-- Theorem 16.2. The strong solution with diffusion √(2R) exists globally,
is pathwise unique and has finite second moments. With an independent Gibbs
initial state its law is Gibbs at every nonnegative time. -/
theorem langevin_existence_and_invariance (fil : Filtration ℝ≥0 m)
    (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J) (pos : R.PosDef)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P)
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (l2 : MemLp ξ 2 P) :
    let S := CFC.sqrt ((2 : ℝ) • R)
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧ (∀ ω, X ω 0 = ξ ω) ∧
      SolvesLangevin W J R S H ξ X ∧ (∀ t : ℝ≥0, Integrable (fun ω => ‖X ω (t : ℝ)‖^2) P) ∧
      (∀ Y, SolvesLangevin W J R S H ξ Y → ∀ ω (t : ℝ≥0), X ω t = Y ω t) ∧
      (P.map ξ = gibbs H Z → IndepFun ξ (fun ω (i : Fin d) (s : ℝ≥0) => W s ω i) P →
        ∀ t : ℝ≥0, P.map (fun ω => X ω (t : ℝ)) = gibbs H Z) := by
  intro S
  have cov : S * S.transpose = (2 : ℝ) • R := sqrt_noise_covariance pos.posSemidef
  obtain ⟨X, ax, start, dynamics⟩ := exists_adapted_langevin fil (toEuclideanCLM (𝕜 := ℝ) J)
    (toEuclideanCLM (𝕜 := ℝ) R) (toEuclideanCLM (𝕜 := ℝ) S) lip ξ init W ad cw w₀
  have moments := (langevin_process_bounds fil _ _ _ lip ξ l2 W ad cw bm X ax dynamics).2
  have sol : SolvesLangevin W J R S H ξ X := by
    simpa only [SolvesLangevin, matrixDrift, map_sub] using dynamics
  refine ⟨X, ax, start, sol, moments, fun _ hy => SolvesLangevin.unique W lip sol hy, ?_⟩
  intro law independent
  exact solution_gibbs W cov reg lip skew hz mass moment (fun _ => ad.measurable) cw w₀ bm joint
    (init.mono (fil.le 0) le_rfl) independent law sol

/-- Gibbs invariance of the transition itself: evolve the product of Gibbs
measure and the Brownian noise law, then take the state marginal at time t. -/
theorem gibbs_transition_invariant (J R S : Matrix (Fin d) (Fin d) ℝ)
    (cov : S * S.transpose = (2 : ℝ) • R) (skew : J.transpose = -J)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (mw : ∀ s, Measurable (W s)) (cw : ∀ ω, Continuous (fun t => W t ω)) (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i, IsPreBrownianReal (fun s ω => W s ω i) P)
    (joint : iIndepFun (fun (i : Fin d) ω (s : ℝ≥0) => W s ω i) P) (t : ℝ≥0) :
    let hb := (toEuclideanCLM (𝕜 := ℝ) (J-R)).lipschitzWith.comp lip
    ((gibbs H Z).prod P).map (fun p => drivenPath hb (factoredDriver S W cw p.2) p.1 t) = gibbs H Z := by
  intro hb
  let μ := gibbs H Z
  have : IsProbabilityMeasure μ := gibbs_probability mass hz
  let W' (s : ℝ≥0) (p : Space d × Ω) := W s p.2
  have sndLaw : MeasurePreserving (Prod.snd : Space d × Ω → Ω) (μ.prod P) P := measurePreserving_snd
  have bm' (i : Fin d) : IsPreBrownianReal (fun s p => W' s p i) (μ.prod P) :=
    ⟨fun I => ((bm i).hasLaw I).comp sndLaw.hasLaw⟩
  have liftLaw {E : Type} [MeasurableSpace E] {f : Ω → E} (mf : Measurable f) :
      (μ.prod P).map (f ∘ Prod.snd) = P.map f := by
    rw [← Measure.map_map mf measurable_snd, sndLaw.map_eq]
  have mc := coords_measurable W mw
  have joint' : iIndepFun (fun (i : Fin d) p (s : ℝ≥0) => W' s p i) (μ.prod P) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((mc i).comp measurable_snd).aemeasurable)).mpr
    change (μ.prod P).map ((fun ω i => coords W i ω) ∘ Prod.snd) =
      Measure.pi (fun i => (μ.prod P).map (coords W i ∘ Prod.snd))
    simp_rw [liftLaw (Measurable.of_eval mc), liftLaw (mc _)]
    exact joint.map_fun_eq_pi_map fun i => (mc i).aemeasurable
  let z := factoredDriver S W cw
  let X (p : Space d × Ω) : C(ℝ, Space d) := ⟨drivenPath hb (z p.2) p.1, (drivenPath_spec hb _ _).1⟩
  have sol : SolvesLangevin W' J R S H Prod.fst X := by
    intro p s
    simpa [X, z, factoredDriver, matrixDrift, W', w₀, add_comm, add_left_comm, add_assoc] using
      (drivenPath_spec hb (z p.2) p.1).2 s s.coe_nonneg
  exact solution_gibbs W' cov reg lip skew hz mass moment (fun s => (mw s).comp measurable_snd)
    (fun p => cw p.2) (fun p => w₀ p.2) bm' joint' measurable_fst
    (indepFun_prod measurable_id (Measurable.of_eval mc)) measurePreserving_fst.map_eq sol t

end TST.Langevin
