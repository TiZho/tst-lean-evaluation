module

public import Mathlib.Analysis.ODE.Gronwall
public import TST.LocationFisher
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Set
open scoped NNReal

variable {d : ℕ}

def density (H : Space d → ℝ) (Z : ℝ) (x : Space d) := Z⁻¹ * Real.exp (-H x)

theorem normalized (H : Space d → ℝ) {Z : ℝ}
    (mass : ∫ x, Real.exp (-H x) = Z) (positive : 0 < Z) :
    (∫ x, density H Z x) = 1 := by
  simp [density, integral_const_mul, mass, positive.ne']

def coord (i : Fin d) : Space d := EuclideanSpace.single i 1

def partialD (i : Fin d) (f : Space d → ℝ) (x : Space d) := fderiv ℝ f x (coord i)

theorem density_partial {H : Space d → ℝ} (h : Differentiable ℝ H) (Z : ℝ)
    (i : Fin d) (x : Space d) :
    partialD i (density H Z) x = -density H Z x * partialD i H x := by
  have der := (((h x).hasFDerivAt.neg.exp).const_mul Z⁻¹).fderiv
  unfold partialD density
  simp only [Pi.neg_apply] at der
  rw [der]
  simp [smul_eq_mul]
  ring

/-- Components of the Fokker–Planck current for constant mobility. -/
def current (J R : Matrix (Fin d) (Fin d) ℝ) (H p : Space d → ℝ) (i : Fin d) (x : Space d) :=
  ∑ j, ((J i j - R i j) * partialD j H x * p x - R i j * partialD j p x)

theorem gibbs_current (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ}
    (h : Differentiable ℝ H) (Z : ℝ) (i : Fin d) :
    current J R H (density H Z) i = fun x => ∑ j, (-J i j) * partialD j (density H Z) x := by
  funext x
  apply Finset.sum_congr rfl
  intro j _
  rw [density_partial h]
  ring

/-- Divergence in the standard orthonormal basis. -/
def divergence (j : Fin d → Space d → ℝ) (x : Space d) := ∑ i, partialD i (j i) x

theorem stationary (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    {H : Space d → ℝ} (h : ContDiff ℝ 2 H) (Z : ℝ) (x : Space d) :
    divergence (current J R H (density H Z)) x = 0 := by
  let p := density H Z
  have hp : ContDiff ℝ 2 p := contDiff_const.mul h.neg.exp
  have dp := (hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have pd (j : Fin d) : Differentiable ℝ (partialD j p) :=
    dp.clm_apply (differentiable_const (c := coord j))
  have mixed (i j : Fin d) : partialD i (partialD j p) x =
      fderiv ℝ (fderiv ℝ p) x (coord i) (coord j) := by
    unfold partialD
    rw [fderiv_clm_apply (dp x) (differentiableAt_const (c := coord j))]
    simp
  have component (i : Fin d) : partialD i (current J R H p i) x =
      ∑ j, (-J i j) * partialD i (partialD j p) x := by
    rw [gibbs_current J R (h.differentiable (by decide)) Z i]
    change fderiv ℝ (fun y => ∑ j, (-J i j) * partialD j p y) x (coord i) = _
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => (pd j x).const_mul (-J i j))]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [((pd j x).hasFDerivAt.const_mul (-J i j)).fderiv]
    rfl
  unfold divergence
  change (∑ i, partialD i (current J R H p i) x) = 0
  simp_rw [component, mixed]
  have symm := hp.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  have antisymm (i j : Fin d) : J j i = -J i j := congrFun (congrFun skew i) j
  have swap := Finset.sum_comm (f := fun i j : Fin d =>
    (-J i j) * fderiv ℝ (fderiv ℝ p) x (coord i) (coord j))
    (s := Finset.univ) (t := Finset.univ)
  conv_rhs at swap =>
    enter [2, i, 2, j]
    rw [antisymm i j, symm (coord j) (coord i)]
  simp only [neg_neg] at swap
  simp only [neg_mul, Finset.sum_neg_distrib] at *
  linarith

theorem drift_lipschitz (J R : Space d →L[ℝ] Space d) {grad : Space d → Space d}
    {K : ℝ≥0} (lip : LipschitzWith K grad) :
    LipschitzWith (‖J - R‖₊ * K) (fun x => (J - R) (grad x)) :=
  (J - R).lipschitzWith.comp lip

theorem drift_growth (J R : Space d →L[ℝ] Space d) {grad : Space d → Space d}
    {K : ℝ≥0} (lip : LipschitzWith K grad) (x : Space d) :
    ‖(J - R) (grad x)‖ ≤ ‖(J - R) (grad 0)‖ + ‖J - R‖ * K * ‖x‖ := by
  have b := (drift_lipschitz J R lip).dist_le_mul x 0
  change dist ((J - R) (grad x)) ((J - R) (grad 0)) ≤ _ at b
  simpa [dist_zero_right, add_comm] using
    (dist_triangle ((J - R) (grad x)) ((J - R) (grad 0)) 0).trans (add_le_add_left b _)

/-- Stability for two integral solutions driven by the same additive path on [0,T].
Subtracting this path gives two ordinary differentiable drift integrals. -/
theorem synchronous_stability {b : Space d → Space d} {K : ℝ≥0} (lip : LipschitzWith K b)
    {X Y w : ℝ → Space d} (cx : Continuous X) (cy : Continuous Y)
    {x₀ y₀ : Space d} {T : ℝ}
    (hx : ∀ t ∈ Icc 0 T, X t = (x₀ + ∫ s in 0..t, b (X s)) + w t)
    (hy : ∀ t ∈ Icc 0 T, Y t = (y₀ + ∫ s in 0..t, b (Y s)) + w t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    dist (X t) (Y t) ≤ dist x₀ y₀ * Real.exp (K * t) := by
  let A := fun u : ℝ => x₀ + ∫ s in 0..u, b (X s)
  let B := fun u : ℝ => y₀ + ∫ s in 0..u, b (Y s)
  have da (u) : HasDerivAt A (b (X u)) u :=
    ((lip.continuous.comp cx).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add x₀
  have db (u) : HasDerivAt B (b (Y u)) u :=
    ((lip.continuous.comp cy).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add y₀
  have translated (u : ℝ) : LipschitzWith K (fun z => b (z + w u)) :=
    LipschitzWith.of_dist_le_mul fun z z' => by simpa using lip.dist_le_mul (z + w u) (z' + w u)
  have est := dist_le_of_trajectories_ODE translated
    ((continuous_iff_continuousAt.mpr fun u => (da u).continuousAt).continuousOn)
    (fun u hu => hx u (Ico_subset_Icc_self hu) ▸ (da u).hasDerivWithinAt)
    ((continuous_iff_continuousAt.mpr fun u => (db u).continuousAt).continuousOn)
    (fun u hu => hy u (Ico_subset_Icc_self hu) ▸ (db u).hasDerivWithinAt)
    (show dist (A 0) (B 0) ≤ dist x₀ y₀ by simp [A, B]) t ht
  rw [hx t ht, hy t ht, dist_add_right]
  simpa only [sub_zero] using est

end TST.Langevin
