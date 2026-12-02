module

public import TST.ContractionError
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace TST.Generator
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Taylor sur une corde paramétrée de 0 à 1. b borne l'oscillation
de la Hessienne évaluée deux fois sur l'incrément. -/
theorem chord (f g k : ℝ → ℝ) (b : ℝ)
    (df : ∀ s ∈ Set.Icc 0 1, HasDerivAt f (g s) s)
    (dg : ∀ s ∈ Set.Icc 0 1, HasDerivAt g (k s) s)
    (osc : ∀ s ∈ Set.Icc 0 1, |k s - k 0| ≤ b) :
    |f 1 - f 0 - g 0 - k 0 / 2| ≤ b := by
  let R := fun s => f s - s*g 0 - s^2*(k 0/2)
  let D := fun s => g s - g 0 - s*k 0
  have d (s) (hs : s ∈ Set.Icc 0 1) : HasDerivAt R (D s) s := by
    convert ((df s hs).sub ((hasDerivAt_id s).mul_const (g 0))).sub
      (((hasDerivAt_id s).pow 2).mul_const (k 0/2)) using 1 <;> first | rfl | (dsimp [D]; ring)
  have dd (s) (hs : s ∈ Set.Icc 0 1) : HasDerivAt D (k s - k 0) s := by
    convert ((dg s hs).sub_const (g 0)).sub ((hasDerivAt_id s).mul_const (k 0)) using 1 <;> first | rfl | simp
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope R D zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  obtain ⟨u,hu,eq'⟩ := exists_hasDerivAt_eq_slope D (fun t => k t - k 0) hs.1
    (fun t ht => (dd t ⟨ht.1,ht.2.trans hs.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => dd t ⟨ht.1.le,ht.2.le.trans hs.2.le⟩)
  rw [sub_zero,eq_div_iff hs.1.ne'] at eq'
  simp [R,D] at eq eq'
  rw [show f 1 - f 0 - g 0 - k 0/2 = (k u-k 0)*s by linarith,
    abs_mul,abs_of_pos hs.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.2.le).trans (osc u ⟨hu.1.le,hu.2.le.trans hs.2.le⟩)

/-- 8.5, version trajectorielle. La limite des sommes du premier ordre
et celle des variations quadratiques pondérées sont des données. -/
theorem ito_sums (N : ℕ → ℕ) (f g k : ℕ → ℕ → ℝ → ℝ) (b : ℕ → ℕ → ℝ)
    (Δ drift noise traceTerm : ℝ)
    (df : ∀ n i s, s ∈ Set.Icc 0 1 → HasDerivAt (f n i) (g n i s) s)
    (dg : ∀ n i s, s ∈ Set.Icc 0 1 → HasDerivAt (g n i) (k n i s) s)
    (osc : ∀ n i s, s ∈ Set.Icc 0 1 → |k n i s - k n i 0| ≤ b n i)
    (tel : ∀ n, ∑ i ∈ range (N n), (f n i 1 - f n i 0) = Δ)
    (small : Tendsto (fun n => ∑ i ∈ range (N n), b n i) atTop (𝓝 0))
    (linear : Tendsto (fun n => ∑ i ∈ range (N n), g n i 0) atTop (𝓝 (drift+noise)))
    (quadratic : Tendsto (fun n => ∑ i ∈ range (N n), k n i 0) atTop (𝓝 traceTerm)) :
    Δ = drift + traceTerm/2 + noise := by
  have bound (n) : |Δ - (∑ i ∈ range (N n), g n i 0) -
      (∑ i ∈ range (N n), k n i 0)/2| ≤ ∑ i ∈ range (N n), b n i := by
    rw [← tel n, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      chord _ _ _ _ (df n i) (dg n i) (osc n i))
  have h := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.sub linear).sub (quadratic.div_const 2)).abs) small
    (Eventually.of_forall bound)
  linarith [le_abs_self (Δ-(drift+noise)-traceTerm/2),
    neg_le_abs (Δ-(drift+noise)-traceTerm/2)]

/-- Les incréments d'une trajectoire discrétisée sont contractés avec le
gradient et la Hessienne au point gauche. -/
theorem ito_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → ℝ) (D : E → E →L[ℝ] ℝ) (Q : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (dh : ∀ x, HasFDerivAt H (D x) x) (dd : ∀ x, HasFDerivAt D (Q x) x)
    (X : ℕ → ℕ → E) (N : ℕ → ℕ) (x y : E) (start : ∀ n, X n 0 = x)
    (stop : ∀ n, X n (N n) = y) (b : ℕ → ℕ → ℝ) (drift noise tr : ℝ) :
    let v := fun n i => X n (i+1) - X n i
    (∀ n i s, s ∈ Set.Icc (0 : ℝ) 1 →
      |Q (X n i + s • v n i) (v n i) (v n i) - Q (X n i) (v n i) (v n i)| ≤ b n i) →
    Tendsto (fun n => ∑ i ∈ range (N n), b n i) atTop (𝓝 0) →
    Tendsto (fun n => ∑ i ∈ range (N n), D (X n i) (v n i)) atTop (𝓝 (drift+noise)) →
    Tendsto (fun n => ∑ i ∈ range (N n), Q (X n i) (v n i) (v n i)) atTop (𝓝 tr) →
    H y - H x = drift + tr/2 + noise := by
  intro v osc small lin quad
  let p := fun n i (s : ℝ) => X n i + s • v n i
  have dp (n i s) : HasDerivAt (p n i) (v n i) s := by
    simpa [p] using ((hasDerivAt_id s).smul_const (v n i)).const_add (X n i)
  apply ito_sums N (fun n i s => H (p n i s)) (fun n i s => D (p n i s) (v n i))
    (fun n i s => Q (p n i s) (v n i) (v n i)) b _ _ _ _ _ _ _ _ small
  · simpa [p] using lin
  · simpa [p] using quad
  · intro n i s _
    exact (dh _).comp_hasDerivAt s (dp n i s)
  · intro n i s _
    simpa using ((dd _).comp_hasDerivAt s (dp n i s)).clm_apply (hasDerivAt_const s (v n i))
  · simpa [p] using osc
  · intro n
    simpa [p,v,start,stop] using sum_range_sub (fun i => H (X n i)) (N n)

open Matrix in
theorem diffusion_trace {I J : Type*} [Fintype I] [Fintype J]
    (S : Matrix I J ℝ) (Q : Matrix I I ℝ) :
    (S * Sᵀ * Q).trace = ∑ j, (S.col j) ⬝ᵥ (Q *ᵥ S.col j) := by
  rw [trace_mul_cycle,trace_mul_cycle,Matrix.mul_assoc]
  rfl

/-- Espérance du bilan intégré, avec échange des intégrales et bruit centré. -/
theorem mean_rate (H L M : ℝ → Ω → ℝ) (t : ℝ)
    (h0 : Integrable (H 0) μ) (noise : ∀ s, Integrable (M s) μ ∧ ∫ ω, M s ω ∂μ = 0)
    (int : ∀ s, Integrable (fun ω => ∫ u in 0..s, L u ω) μ)
    (exchange : ∀ s, (∫ ω, (∫ u in 0..s, L u ω) ∂μ) = ∫ u in 0..s, ∫ ω, L u ω ∂μ)
    (balance : ∀ s, ∀ᵐ ω ∂μ, H s ω = H 0 ω + (∫ u in 0..s, L u ω) + M s ω)
    (cont : Continuous (fun s => ∫ ω, L s ω ∂μ)) :
    HasDerivAt (fun s => ∫ ω, H s ω ∂μ) (∫ ω, L t ω ∂μ) t := by
  have eq (s) : (∫ ω, H s ω ∂μ) = (∫ ω, H 0 ω ∂μ) + ∫ u in 0..s, ∫ ω, L u ω ∂μ := by
    have add : Integrable (fun ω => H 0 ω + ∫ u in 0..s, L u ω) μ := h0.add (int s)
    rw [integral_congr_ae (balance s),integral_add add (noise s).1,
      integral_add h0 (int s),exchange,(noise s).2,add_zero]
  rw [funext eq]
  exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 t)
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).const_add _

/-- 8.6. Dynkin à l'arrêt τ ∧ n et disparition du terme de frontière. -/
theorem exit_time (τ : Ω → ℝ) (m : ℝ) (boundary : ℕ → ℝ)
    (int : Integrable τ μ) (nn : ∀ ω, 0 ≤ τ ω)
    (dynkin : ∀ n : ℕ, boundary n = m - ∫ ω, min (τ ω) (n : ℝ) ∂μ)
    (absorbed : Tendsto boundary atTop (𝓝 0)) : m = ∫ ω, τ ω ∂μ := by
  have lim : Tendsto (fun n : ℕ => ∫ ω, min (τ ω) (n : ℝ) ∂μ) atTop (𝓝 (∫ ω, τ ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence τ
    · intro n
      exact (int.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    · exact int
    · intro n
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (nn ω) (Nat.cast_nonneg _))]
        exact min_le_left _ _
    · apply Eventually.of_forall
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ ω))] with n hn
      exact (min_eq_left hn).symm
  have h : Tendsto boundary atTop (𝓝 (m - ∫ ω, τ ω ∂μ)) :=
    (tendsto_const_nhds.sub lim).congr' (Eventually.of_forall fun n => (dynkin n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique h absorbed)

/-- Formule arrêtée de Dynkin avec générateur égal à −1 avant la sortie.
La valeur au temps exact de sortie n'affecte pas l'intégrale. -/
theorem dynkin_exit (τ : Ω → ℝ) (m : ℝ) (boundary : ℕ → ℝ) (L : Ω → ℝ → ℝ)
    (int : Integrable τ μ) (nn : ∀ ω, 0 ≤ τ ω)
    (inside : ∀ᵐ ω ∂μ, ∀ s ∈ Set.Ico 0 (τ ω), L ω s = -1)
    (dynkin : ∀ n : ℕ, boundary n = m + ∫ ω, (∫ s in 0..min (τ ω) (n : ℝ), L ω s) ∂μ)
    (absorbed : Tendsto boundary atTop (𝓝 0)) : m = ∫ ω, τ ω ∂μ := by
  apply exit_time μ τ m boundary int nn _ absorbed
  intro n
  have eq : ∀ᵐ ω ∂μ, (∫ s in 0..min (τ ω) (n : ℝ), L ω s) = -min (τ ω) n := by
    filter_upwards [inside] with ω h
    have lo := le_min (nn ω) (Nat.cast_nonneg n)
    rw [intervalIntegral.integral_of_le lo, ← integral_Ico_eq_integral_Ioc]
    rw [setIntegral_congr_fun measurableSet_Ico (fun s hs =>
      h s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩)]
    simp [Real.volume_real_Ico,lo]
  rw [dynkin,integral_congr_ae eq,integral_neg,sub_eq_add_neg]

end TST.Generator
