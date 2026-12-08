module

public import TST.RelativeDissipation
public import TST.LangevinDuality
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
namespace TST.RelativeDissipation
open MeasureTheory Filter Set GaussianModel Langevin Finset
open scoped Topology ContDiff
variable {d : ℕ}

private theorem partial_regular {n : ℕ} {f : Space d → ℝ} (h : ContDiff ℝ (n + 1 : ℕ) f)
    (i : Fin d) : ContDiff ℝ n (partialD i f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem current_regular (J R : Matrix (Fin d) (Fin d) ℝ) {H q : Space d → ℝ}
    (hH : ContDiff ℝ 2 H) (hq : ContDiff ℝ 2 q) (i : Fin d) :
    ContDiff ℝ 1 (current J R H q i) := by
  apply ContDiff.sum
  intro j _
  exact ((contDiff_const.mul (partial_regular (n := 1) hH j)).mul (hq.of_le (by decide))).sub
    (contDiff_const.mul (partial_regular (n := 1) hq j))

/-- The probability current is the spatial adjoint of the very same backward
generator used in the martingale problem. Compact support kills boundary terms. -/
theorem generator_current_adjoint (J R : Matrix (Fin d) (Fin d) ℝ) {H q g : Space d → ℝ}
    (hH : ContDiff ℝ 2 H) (hq : ContDiff ℝ 2 q) (nn : ∀ x, 0 ≤ q x)
    (hg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) :
    (∫ x, langevinGenerator J R H g x ∂law q) = ∫ x, g x * (-divergence (current J R H q) x) := by
  let F := current J R H q
  have rg i := partial_regular (n := 1) hg i
  have dg i : HasCompactSupport (partialD i g) := cg.fderiv_apply ℝ (coord i)
  have cq i := (partial_regular (n := 1) hq i).continuous
  have cH i := (partial_regular (n := 1) hH i).continuous
  have reg i := current_regular J R hH hq i
  have bp : Parts g F := {
    test_diff := hg.differentiable (by decide)
    flux_diff := fun i => (reg i).differentiable one_ne_zero
    left_int := fun i => (((rg i).continuous).mul (reg i).continuous).integrable_of_hasCompactSupport
      (dg i).mul_right
    right_int := fun i => (hg.continuous.mul (partial_regular (n := 0) (reg i) i).continuous).integrable_of_hasCompactSupport cg.mul_right
    product_int := fun i => (hg.continuous.mul (reg i).continuous).integrable_of_hasCompactSupport cg.mul_right }
  simp only [mul_neg, integral_neg, integral_law hq.continuous.measurable nn]
  change _ = -∫ x, g x * divergence F x
  rw [bp.integral, neg_neg]
  let drift (i j : Fin d) x := (J i j - R i j) * (partialD j H x * q x) * partialD i g x
  let deriv (i j : Fin d) x := q x * partialD j (partialD i g) x
  let flux (i j : Fin d) x := partialD j q x * partialD i g x
  have idrift i j : Integrable (drift i j) := ((continuous_const.mul ((cH j).mul hq.continuous)).mul
    (rg i).continuous).integrable_of_hasCompactSupport (dg i).mul_left
  have ideriv i j : Integrable (deriv i j) :=
    (hq.continuous.mul (partial_regular (n := 0) (rg i) j).continuous).integrable_of_hasCompactSupport
      ((dg i).fderiv_apply ℝ (coord j)).mul_left
  have iflux i j : Integrable (flux i j) := ((cq j).mul (rg i).continuous).integrable_of_hasCompactSupport
    (dg i).mul_left
  have parts i j : (∫ x, deriv i j x) = -∫ x, flux i j x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := coord j) (iflux i j) (ideriv i j)
      ((hq.continuous.mul (rg i).continuous).integrable_of_hasCompactSupport (dg i).mul_left)
      (fun x _ => hq.differentiable (by decide) x) (fun x _ => (rg i).differentiable one_ne_zero x)
  have lhs x : q x * langevinGenerator J R H g x = ∑ i, ∑ j, (drift i j x + R i j * deriv i j x) := by
    simp only [langevinGenerator, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [drift, deriv]; ring
  have rhs x : pairing g F x = ∑ i, ∑ j, (drift i j x - R i j * flux i j x) := by
    simp only [pairing, F, current, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [drift, flux]; ring
  change (∫ x, q x * langevinGenerator J R H g x) = ∫ x, pairing g F x
  simp_rw [lhs, rhs]
  have il i j : Integrable (fun x => drift i j x + R i j * deriv i j x) := (idrift i j).add ((ideriv i j).const_mul (R i j))
  have ir i j : Integrable (fun x => drift i j x - R i j * flux i j x) := (idrift i j).sub ((iflux i j).const_mul (R i j))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ fun j _ => il i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum univ fun j _ => ir i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => il i j), integral_finsetSum _ (fun j _ => ir i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_add (idrift i j) ((ideriv i j).const_mul _),
    integral_sub (idrift i j) ((iflux i j).const_mul _), integral_const_mul, integral_const_mul, parts]
  ring

/-- At each interior time, a regular density for the 16.2 weak flow satisfies
the classical forward equation. The test derivative is the permission to
differentiate the density under compactly supported integrals. -/
theorem forward_density_velocity (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ}
    (hH : ContDiff ℝ 2 H) {q : ℝ → Space d → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (weak : WeakForward (langevinGenerator J R H) T (fun s => law (q s)))
    (hq : ContDiff ℝ 2 (q t)) (nn : ∀ x, 0 ≤ q t x)
    {v : Space d → ℝ} (cv : Continuous v)
    (differentiate : ∀ g : Space d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      HasDerivAt (fun s => ∫ x, g x ∂law (q s)) (∫ x, g x * v x) t) :
    v = fun x => -divergence (current J R H (q t)) x := by
  have cont : Continuous (fun x => -divergence (current J R H (q t)) x) :=
    (continuous_finsetSum _ fun i _ => (partial_regular (n := 0) (current_regular J R hH hq i) i).continuous).neg
  apply (cv.ae_eq_iff_eq (μ := volume) cont).mp
  apply ae_eq_of_integral_contDiff_smul_eq cv.locallyIntegrable cont.locallyIntegrable
  intro g hg cg
  have g₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have gen := generator_test J R (hH.of_le (by decide)) g₂ cg
  have der := (weak.hasDerivWithinAt_pairing g₂ cg gen.1 gen.2 (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  exact ((differentiate g hg cg).unique der).trans (generator_current_adjoint J R hH hq nn g₂ cg)

/-- The entropy dissipation identity for regular marginal densities of the
weak Langevin flow. The density derivatives are identified from the weak law,
without postulating a separate forward PDE. -/
theorem weak_flow_dissipation (J R : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) (pos : R.PosSemidef)
    {H : Space d → ℝ} (hH : ContDiff ℝ 2 H) {Z : ℝ} (hZ : 0 < Z)
    (mass : ∫ x, Real.exp (-H x) = Z) (q v : ℝ → Space d → ℝ) {T t : ℝ}
    (weak : WeakForward (langevinGenerator J R H) T (fun s => law (q s)))
    {U : Set ℝ} (nh : U ∈ 𝓝 t) (inside : U ⊆ Ioo 0 T)
    (regular : ∀ s ∈ U, ContDiff ℝ 2 (q s)) (positive : ∀ s ∈ U, ∀ x, 0 < q s x)
    (finite : ∀ s ∈ U, tension (law (q s)) (gibbs H Z) ≠ ⊤)
    (cv : ∀ s ∈ U, Continuous (v s))
    (velocity : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun u => q u x) (v s x) s)
    (differentiate : ∀ s ∈ U, ∀ g : Space d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      HasDerivAt (fun u => ∫ x, g x ∂law (q u)) (∫ x, g x * v s x) s)
    (evolving : Parts (fun x => logRatio (q t) (density H Z) x + 1) (current J R H (q t)))
    (reference : Parts (fun x => q t x / density H Z x) (current J R H (density H Z)))
    (bound : Space d → ℝ) (bound_int : Integrable bound)
    (dominated : ∀ᵐ x ∂volume, ∀ s ∈ U, |(logRatio (q s) (density H Z) x + 1) * v s x| ≤ bound x) :
    HasDerivAt (fun s => (tension (law (q s)) (gibbs H Z)).toReal)
      (-fisher R (q t) (density H Z)) t ∧
    0 ≤ fisher R (q t) (density H Z) := by
  have equation s (hs : s ∈ U) := forward_density_velocity J R hH (inside hs) weak
    (regular s hs) (fun x => (positive s hs x).le) (cv s hs) (differentiate s hs)
  apply fixed_reference_dissipation J R skew pos hH hZ mass q nh
    (fun s hs => (regular s hs).differentiable (by decide)) positive
    (fun s hs => (weak s (Ioo_subset_Icc_self (inside hs))).1) finite _ evolving reference bound bound_int
  · filter_upwards [dominated] with x hx s hs
    simpa only [equation s hs] using hx s hs
  · filter_upwards [velocity] with x hx s hs
    simpa only [equation s hs] using hx s hs

end TST.RelativeDissipation
