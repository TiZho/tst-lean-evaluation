module

public import TST.PathIncrements
public import TST.LangevinCompensation
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace TST.FieldPotential
open GaussianModel Langevin MeasureTheory Filter Set Finset
open scoped Topology unitInterval RealInnerProductSpace

/-- Global Poincaré lemma for a differentiable real one-form. Integrals on
straight segments are used only inside balls contained in the domain. -/
theorem exists_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (op : IsOpen s) (hs : IsSimplyConnected s)
    {ω : E → E →L[ℝ] ℝ} (diff : DifferentiableOn ℝ ω s)
    (symm : ∀ a ∈ s, ∀ u v, fderiv ℝ ω a u v = fderiv ℝ ω a v u) :
    ∃ H : E → ℝ, ∀ x ∈ s, HasFDerivAt H (ω x) x := by
  classical
  have := hs.simplyConnectedSpace
  choose ρ positive sub using fun c : s => Metric.isOpen_iff.mp op c.val c.property
  let B (c : s) := Metric.ball c.val (ρ c)
  let W (c : s) : Set s := Subtype.val ⁻¹' B c
  let δ (a b : s) := curveIntegral ω (Path.segment a.val b.val)
  have convex (c : s) : Convex ℝ (B c) := convex_ball _ _
  have mem (c : s) : c ∈ W c := Metric.mem_ball_self (positive c)
  have der (c : s) (a : E) (ha : a ∈ B c) :
      HasFDerivWithinAt ω (fderiv ℝ ω a) (B c) a :=
    (diff.differentiableAt (op.mem_nhds (sub c ha))).hasFDerivAt.hasFDerivWithinAt
  have add : PathIncrements.Additive W δ := by
    intro c a b d ha hb hd
    exact (convex c).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      (der c) (fun u hu v _ w _ => symm u (sub c hu) v w)
      (a := a.val) (b := b.val) (c := d.val) ha hb hd
  obtain ⟨U, inc⟩ := PathIncrements.exists_potential
    (fun _ => Metric.isOpen_ball.preimage continuous_subtype_val) mem add
  refine ⟨fun x => if hx : x ∈ s then U ⟨x, hx⟩ else 0, ?_⟩
  intro x hx
  let c : s := ⟨x, hx⟩
  have center : x ∈ B c := mem c
  have near : B c ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds center
  have localDer := (convex c).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (der c) (fun u hu v _ w _ => symm u (sub c hu) v w) center center
  apply ((localDer.hasFDerivAt near).add_const (U c)).congr_of_eventuallyEq
  filter_upwards [near] with y hy
  rw [dite_eq_left (sub c hy)]
  have line (t : I) : Path.segment x y t ∈ B c :=
    (convex c).lineMap_mem center hy t.property
  let q : Path c (⟨y, sub c hy⟩ : s) :=
    { toFun := fun t => ⟨Path.segment x y t, sub c (line t)⟩
      continuous_toFun := (Path.segment x y).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment x y).source
      target' := Subtype.ext (Path.segment x y).target }
  exact sub_eq_iff_eq_add.mp (inc q c line)

variable {d : ℕ} {s : Set (Space d)} {v : Space d → Space d}

private def form (v : Space d → Space d) (x : Space d) :=
  InnerProductSpace.toDual ℝ (Space d) (v x)

private theorem component (x : Space d) (diff : DifferentiableAt ℝ (form v) x)
    (i j : Fin d) :
    partialD j (fun y => v y i) x = fderiv ℝ (form v) x (coord j) (coord i) := by
  have eq : (fun y => v y i) = fun y => form v y (coord i) := by
    funext y
    simp [form, coord, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  unfold partialD
  rw [eq, fderiv_clm_apply diff (differentiableAt_const (c := coord i))]
  simp

private theorem symmetric_of_coordinates (Q : Space d →L[ℝ] Space d →L[ℝ] ℝ)
    (h : ∀ i j, Q (coord i) (coord j) = Q (coord j) (coord i)) (u w : Space d) :
    Q u w = Q w u := by
  have expand (a b : Space d) :
      Q a b = ∑ i, ∑ j, b i * (a j * Q (coord j) (coord i)) := by
    rw [expand_linear (Q a) b]
    apply sum_congr rfl
    intro i _
    rw [expand_linear Q a, sum_apply, Finset.smul_sum]
    simp
  rw [expand u w, expand w u, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h, mul_left_comm]

/-- Proposition 16.9. The equalities are required at every point of the
domain. The potential is unconstrained off the domain. -/
theorem gradient_iff_cross_partials (op : IsOpen s) (hs : IsSimplyConnected s)
    (hv : ContDiffOn ℝ 1 v s) :
    (∃ H : Space d → ℝ, ∀ x ∈ s, HasGradientAt H (v x) x) ↔
      ∀ x ∈ s, ∀ i j, partialD j (fun y => v y i) x = partialD i (fun y => v y j) x := by
  have smooth : ContDiffOn ℝ 1 (form v) s :=
    (InnerProductSpace.toDual ℝ (Space d)).toContinuousLinearMap.contDiff.comp_contDiffOn hv
  have diff := smooth.differentiableOn one_ne_zero
  have coord_eq (x : Space d) (hx : x ∈ s) :=
    component x (diff.differentiableAt (op.mem_nhds hx))
  constructor
  · rintro ⟨H, grad⟩ x hx i j
    have eq : EqOn (fderiv ℝ H) (form v) s := fun y hy => (grad y hy).hasFDerivAt.fderiv
    have twice : ContDiffOn ℝ (1 + 1) H s :=
      (contDiffOn_succ_iff_fderiv_of_isOpen op).mpr
        ⟨fun y hy => (grad y hy).differentiableAt.differentiableWithinAt, by simp, smooth.congr eq⟩
    have nearby : fderiv ℝ H =ᶠ[𝓝 x] form v := eq.eventuallyEq_of_mem (op.mem_nhds hx)
    rw [coord_eq x hx, coord_eq x hx, ← nearby.fderiv_eq]
    exact (twice.contDiffAt (op.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) (coord j) (coord i)
  · intro cross
    simp only [hasGradientAt_iff_hasFDerivAt]
    apply exists_primitive op hs diff
    intro x hx
    apply symmetric_of_coordinates
    intro i j
    rw [← coord_eq x hx, ← coord_eq x hx]
    exact cross x hx j i

/-- Two potentials for the same field differ by one constant on the domain. -/
theorem unique_mod_constant (op : IsOpen s) (hs : IsSimplyConnected s)
    {H G : Space d → ℝ} (hH : ∀ x ∈ s, HasGradientAt H (v x) x)
    (hG : ∀ x ∈ s, HasGradientAt G (v x) x) :
    ∃ c : ℝ, ∀ x ∈ s, H x = G x + c := by
  apply op.exists_eq_add_of_fderiv_eq (𝕜 := ℝ) hs.isPathConnected.isConnected.isPreconnected
    (fun x hx => (hH x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hG x hx).differentiableAt.differentiableWithinAt)
  exact fun x hx => (hH x hx).hasFDerivAt.fderiv.trans (hG x hx).hasFDerivAt.fderiv.symm

/-- The example in 16.9. The field is a gradient, yet the Gibbs weight
dominates one on the whole real line. -/
theorem negative_quadratic :
    (∀ x : ℝ, HasGradientAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x) ∧
    ¬ Integrable (fun x : ℝ => Real.exp (- (-(x ^ 2) / 2))) volume := by
  constructor
  · intro x
    apply HasDerivAt.hasGradientAt'
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  · intro h
    have one : Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
      apply h.mono' aestronglyMeasurable_const
      filter_upwards with x
      rw [norm_one]
      exact Real.one_le_exp (by linarith [sq_nonneg x])
    have finite := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp one
    exact (ne_of_lt finite.measure_univ_lt_top) Real.volume_univ

end TST.FieldPotential
