module

public import TST.LangevinExpectation
public import TST.ContractionError

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace
variable {d : ℕ}

/-- Synchronous contraction of the additive flow under a negative upper bound
on the symmetric part of the Jacobian of its drift. -/
theorem drivenPath_contraction {b : Space d → Space d} {K : ℝ≥0} (hb : LipschitzWith K b)
    {k : ℝ} (hk : 0 < k) (db : Differentiable ℝ b)
    (jac : ∀ x v, ⟪v, fderiv ℝ b x v⟫ ≤ -k * ‖v‖^2)
    (z : C(ℝ, Space d)) (x y : Space d) (t : ℝ≥0) :
    dist (drivenPath hb z x t) (drivenPath hb z y t) ≤ Real.exp (-k*t) * dist x y := by
  let w (s : ℝ) := z s - z 0
  let A (a : Space d) (s : ℝ) := a + ∫ u in 0..s, b (drivenPath hb z a u)
  have path (a : Space d) (s : ℝ) (hs : 0 ≤ s) : drivenPath hb z a s = A a s + w s := by
    rw [(drivenPath_spec hb z a).2 s hs]
    dsimp [A, w]
    abel
  have der (a : Space d) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (A a) (b (A a s + w s)) s := by
    rw [← path a s hs]
    exact ((hb.continuous.comp (drivenPath_spec hb z a).1).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add a
  have est := ContractionError.contraction (univ : Set (Space d)) convex_univ
    (fun s a => b (a + w s)) (fun s a => fderiv ℝ b (a + w s))
    (A x) (A y) (fun _ => 0) t k 0 hk
    (fun s _ a _ => by
      simpa [Function.comp_def] using! (db (a + w s)).hasFDerivAt.comp a ((hasFDerivAt_id a).add_const (w s)))
    (fun s _ a _ => jac (a + w s)) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun s hs => by simpa using der x s hs.1) (fun s hs => der y s hs.1)
    (fun _ _ => by simp) t ⟨t.coe_nonneg, le_rfl⟩
  rw [path x t t.coe_nonneg, path y t t.coe_nonneg, dist_add_right, dist_eq_norm, dist_eq_norm]
  simpa [A] using est

/-- All joint measures with the specified first and second marginals. -/
structure Coupling (μ ν : Measure (Space d)) where
  law : Measure (Space d × Space d)
  fst : law.map Prod.fst = μ
  snd : law.map Prod.snd = ν

private def displacement (p : Space d × Space d) := p.1 - p.2
private lemma measurable_displacement : Measurable (displacement (d := d)) := measurable_fst.sub measurable_snd

/-- Quadratic Wasserstein distance as the infimum of the L² displacement over all couplings.
The extended nonnegative value also allows laws without second moments. -/
def wasserstein₂ (μ ν : Measure (Space d)) : ℝ≥0∞ :=
  ⨅ π : Coupling μ ν, eLpNorm (fun p : Space d × Space d => p.1 - p.2) 2 π.law

variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private def independentCoupling : Coupling μ ν :=
  ⟨μ.prod ν, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq⟩

omit [IsProbabilityMeasure ν] in
private theorem coupling_probability (π : Coupling μ ν) : IsProbabilityMeasure π.law := by
  apply (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).mp
  rw [π.fst]
  infer_instance

/-- Finite second moments make the transport distance finite. -/
theorem wasserstein₂_lt_top (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) : wasserstein₂ μ ν < ⊤ := by
  let π := independentCoupling (μ := μ) (ν := ν)
  unfold wasserstein₂
  apply (iInf_le _ π).trans_lt
  exact ((hμ.comp_measurePreserving (measurePreserving_fst (ν := ν))).sub
    (hν.comp_measurePreserving (measurePreserving_snd (μ := μ)))).eLpNorm_lt_top

/-- Taking one step of the same random map in both coordinates transports every initial coupling. -/
theorem wasserstein₂_shared_noise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Space d × Ω → Space d) (mF : Measurable F) (c : ℝ≥0)
    (lip : ∀ ω x y, dist (F (x,ω)) (F (y,ω)) ≤ c * dist x y) :
    wasserstein₂ ((μ.prod P).map F) ((ν.prod P).map F) ≤ c * wasserstein₂ μ ν := by
  have : Nonempty (Coupling μ ν) := ⟨independentCoupling⟩
  simp only [wasserstein₂]
  rw [ENNReal.mul_iInf (fun h => (ENNReal.coe_ne_top h).elim)]
  apply le_iInf
  intro π
  have : IsProbabilityMeasure π.law := coupling_probability π
  let left := Prod.map (Prod.fst : Space d × Space d → Space d) (id : Ω → Ω)
  let right := Prod.map (Prod.snd : Space d × Space d → Space d) (id : Ω → Ω)
  have ml : Measurable left := measurable_fst.prodMap measurable_id
  have mr : Measurable right := measurable_snd.prodMap measurable_id
  have project {f : Space d × Space d → Space d} (mf : Measurable f) :
      (π.law.prod P).map (Prod.map f id) = (π.law.map f).prod P := by
    simpa using (Measure.map_prod_map π.law P mf (measurable_id (α := Ω))).symm
  let pair p := (F (left p), F (right p))
  have mp : Measurable pair := (mF.comp ml).prodMk (mF.comp mr)
  let γ : Coupling ((μ.prod P).map F) ((ν.prod P).map F) :=
    ⟨(π.law.prod P).map pair, by
      rw [Measure.map_map measurable_fst mp]
      change (π.law.prod P).map (F ∘ left) = _
      rw [← Measure.map_map mF ml, project measurable_fst, π.fst], by
      rw [Measure.map_map measurable_snd mp]
      change (π.law.prod P).map (F ∘ right) = _
      rw [← Measure.map_map mF mr, project measurable_snd, π.snd]⟩
  apply (iInf_le _ γ).trans
  change eLpNorm displacement 2 ((π.law.prod P).map pair) ≤ _
  rw [eLpNorm_map_measure measurable_displacement.aestronglyMeasurable mp.aemeasurable]
  have pointwise (p : (Space d × Space d) × Ω) :
      ‖displacement (pair p)‖₊ ≤ c * ‖displacement p.1‖₊ := by
    change nndist (F (p.1.1,p.2)) (F (p.1.2,p.2)) ≤ c * nndist p.1.1 p.1.2
    exact_mod_cast lip p.2 p.1.1 p.1.2
  have est := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (μ := π.law.prod P) (g := displacement ∘ Prod.fst) (c := c)
    (measurable_displacement.comp mp).aestronglyMeasurable (ae_of_all _ pointwise) 2
  change _ ≤ (c : ℝ≥0∞) * eLpNorm displacement 2 π.law
  simpa only [eLpNorm_comp_measurePreserving measurable_displacement.aestronglyMeasurable
    (measurePreserving_fst (ν := P)), ENNReal.smul_def, smul_eq_mul] using est

/-- If the infimum of quadratic transport costs vanishes, all compact smooth
tests have the same integral, hence the two probability measures coincide. -/
theorem eq_of_wasserstein₂_zero (h : wasserstein₂ μ ν = 0) : μ = ν := by
  apply measure_eq_of_compact_tests
  intro f hf hc
  obtain ⟨A, lip⟩ := compact_terminal_lipschitz hf hc
  have : Nonempty (Coupling μ ν) := ⟨independentCoupling⟩
  have bound : ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ₑ ≤ (A : ℝ≥0∞) * wasserstein₂ μ ν := by
    rw [wasserstein₂, ENNReal.mul_iInf (fun e => (ENNReal.coe_ne_top e).elim)]
    apply le_iInf
    intro π
    have : IsProbabilityMeasure π.law := coupling_probability π
    have pf : MeasurePreserving Prod.fst π.law μ := ⟨measurable_fst, π.fst⟩
    have ps : MeasurePreserving Prod.snd π.law ν := ⟨measurable_snd, π.snd⟩
    let D (p : Space d × Space d) := f p.1 - f p.2
    have md : Measurable D := (hf.continuous.measurable.comp measurable_fst).sub
      (hf.continuous.measurable.comp measurable_snd)
    have integral : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) = ∫ p, D p ∂π.law := by
      have project {g : Space d × Space d → Space d} {ρ : Measure (Space d)} (mg : Measurable g)
          (law : π.law.map g = ρ) : (∫ x, f x ∂ρ) = ∫ p, f (g p) ∂π.law := by
        rw [← law, integral_map mg.aemeasurable hf.continuous.aestronglyMeasurable]
      rw [project measurable_fst π.fst, project measurable_snd π.snd]
      exact (integral_sub (pf.integrable_comp_of_integrable (hf.continuous.integrable_of_hasCompactSupport hc))
        (ps.integrable_comp_of_integrable (hf.continuous.integrable_of_hasCompactSupport hc))).symm
    rw [integral]
    apply (eNorm_integral_le_lintegral_eNorm _).trans
    rw [← eLpNorm_one_eq_lintegral_eNorm md.aestronglyMeasurable]
    apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul md.aestronglyMeasurable
      (ae_of_all _ fun p => (show ‖D p‖₊ ≤ A * ‖p.1-p.2‖₊ by
        exact_mod_cast (show ‖D p‖ ≤ (A : ℝ) * ‖p.1-p.2‖ by simpa [D, dist_eq_norm] using lip.dist_le_mul p.1 p.2))) 2
  simpa [h, sub_eq_zero] using bound

end TST.Langevin
