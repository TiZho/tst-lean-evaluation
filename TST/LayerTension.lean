module

public import TST.LayerApproximation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.Architecture.Tension
open Filter Finset
open scoped NNReal Topology

section Pullback
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {f g : X → Y} {H : Y → ℝ} {x : X} {M N : X →L[ℝ] Y} {ε : ℝ}

/-- The gradient is the vector representing the differential of H ∘ f.
In orthonormal coordinates the adjoint is the transpose of the Jacobian. -/
theorem gradient_comp (df : HasFDerivAt f M x) (dh : DifferentiableAt ℝ H (f x)) :
    gradient (H ∘ f) x = M.adjoint (gradient H (f x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    inner_gradient_left, (dh.hasFDerivAt.comp x df).fderiv]
  rfl

omit [CompleteSpace Y] in
/-- Agreement on an open set preserves the input Jacobian and the input
tension for a common potential. No equality of hidden states is used. -/
theorem agree_on_open (H : Y → ℝ) {U : Set X} (op : IsOpen U) (same : Set.EqOn f g U)
    (hx : x ∈ U) :
    fderiv ℝ f x = fderiv ℝ g x ∧ gradient (H ∘ f) x = gradient (H ∘ g) x := by
  have eq : f =ᶠ[𝓝 x] g := by
    filter_upwards [op.mem_nhds hx] with y hy using same hy
  have comp : H ∘ f =ᶠ[𝓝 x] H ∘ g := eq.mono fun _ h => congrArg H h
  exact ⟨eq.fderiv_eq, comp.gradient_eq⟩

theorem adjoint_bound (A : X →L[ℝ] Y) (v : Y) : ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖ := by
  simpa only [ContinuousLinearMap.adjoint.norm_map] using A.adjoint.le_opNorm v

/-- Separate the effect of changing the Jacobian from that of changing
the vector being pulled back. -/
theorem adjoint_error (M N : X →L[ℝ] Y) (u v : Y) :
    ‖M.adjoint u - N.adjoint v‖ ≤ ‖M - N‖ * ‖u‖ + ‖N‖ * ‖u - v‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (N.adjoint u) _).trans
  apply add_le_add
  · simpa only [map_sub, sub_apply] using adjoint_bound (M - N) u
  · rw [← map_sub]
    exact adjoint_bound N _

variable {S : Set Y} {K : ℝ≥0}

/-- For nonlinear maps the Jacobian error and the output error enter separately. -/
theorem nonlinear_error (df : HasFDerivAt f M x) (dg : HasFDerivAt g N x)
    (hf : DifferentiableAt ℝ H (f x)) (hg : DifferentiableAt ℝ H (g x))
    (lip : LipschitzOnWith K (gradient H) S) (fx : f x ∈ S) (gx : g x ∈ S) :
    ‖gradient (H ∘ f) x - gradient (H ∘ g) x‖ ≤
      ‖M - N‖ * ‖gradient H (f x)‖ + ‖N‖ * K * ‖f x - g x‖ := by
  rw [gradient_comp df hf, gradient_comp dg hg, mul_assoc ‖N‖]
  exact (adjoint_error M N _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lip.norm_sub_le fx gx) (norm_nonneg _)))

/-- Proposition 29.6, in the adjoint notation of the manuscript. -/
theorem pullback_error (err : ‖M - N‖ ≤ ε) (lip : LipschitzOnWith K (gradient H) S)
    (mx : M x ∈ S) (nx : N x ∈ S) :
    ‖M.adjoint (gradient H (M x)) - N.adjoint (gradient H (N x))‖ ≤
      ε * ‖gradient H (M x)‖ + ‖N‖ * K * ε * ‖x‖ := by
  have out : ‖M x - N x‖ ≤ ε * ‖x‖ := (M - N).le_of_opNorm_le err x
  apply (adjoint_error M N _ _).trans
  refine add_le_add (mul_le_mul_of_nonneg_right err (norm_nonneg _)) ?_
  rw [mul_assoc (‖N‖ * K), mul_assoc ‖N‖]
  exact mul_le_mul_of_nonneg_left
    ((lip.norm_sub_le mx nx).trans (mul_le_mul_of_nonneg_left out K.coe_nonneg)) (norm_nonneg _)

/-- The same estimate for the actual gradients of the composed potentials. -/
theorem linear_error (err : ‖M - N‖ ≤ ε) (lip : LipschitzOnWith K (gradient H) S)
    (mx : M x ∈ S) (nx : N x ∈ S)
    (hm : DifferentiableAt ℝ H (M x)) (hn : DifferentiableAt ℝ H (N x)) :
    ‖gradient (H ∘ M) x - gradient (H ∘ N) x‖ ≤
      ε * ‖gradient H (M x)‖ + ‖N‖ * K * ε * ‖x‖ := by
  rw [gradient_comp M.hasFDerivAt hm, gradient_comp N.hasFDerivAt hn]
  exact pullback_error err lip mx nx

end Pullback

section Architecture
open Approximation
variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] {L : ℕ} {g : ℕ → ℝ}

/-- The operator-optimal chain from 29.5 also has a certified tension error.
No claim of minimizing this second error is required. -/
theorem optimal_chain [CompleteSpace (E 0)] [CompleteSpace (E L)]
    (M : E 0 →L[ℝ] E L) (hL : 0 < L) (pos : ∀ i < L, 0 < g i)
    {H : E L → ℝ} (dh : Differentiable ℝ H) {K : ℝ≥0} (lip : LipschitzWith K (gradient H)) :
    let G := ∏ i ∈ range L, g i
    let δ := error M (width E L) G
    ∃ W : ∀ i, E i →L[ℝ] E (i+1), (∀ i < L, ‖W i‖ ≤ g i) ∧ ‖M - chain W L‖ = δ ∧
      ∀ x, ‖gradient (H ∘ M) x - gradient (H ∘ (chain W L)) x‖ ≤
        δ * ‖gradient H (M x)‖ + G * K * δ * ‖x‖ := by
  intro G δ
  obtain ⟨W, cap, eq⟩ := (minimum_error M hL pos).1
  refine ⟨W, cap, eq, fun x => ?_⟩
  have bound := linear_error eq.le (lip.lipschitzOnWith (s := Set.univ))
    (Set.mem_univ (M x)) (Set.mem_univ (chain W L x)) (dh _) (dh _)
  have he : 0 ≤ δ := (norm_nonneg _).trans_eq eq
  apply bound.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_le_budget W L g cap) K.coe_nonneg) he) (norm_nonneg _))

end Architecture

namespace Example

/-- The terminal potential used in §29.5. -/
def potential (y : ℝ) := y + y ^ 2 / 2

theorem potential_deriv (y : ℝ) : HasDerivAt potential (1 + y) y := by
  unfold potential
  convert (hasDerivAt_id' y).add (((hasDerivAt_id' y).pow 2).div_const 2) using 1
  ring

theorem potential_gradient (y : ℝ) : gradient potential y = 1 + y := by
  rw [gradient_eq_deriv', (potential_deriv y).deriv]

theorem potential_lipschitz : LipschitzWith 1 (gradient potential) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [potential_gradient, Real.dist_eq]

/-- Oscillations whose amplitude vanishes but whose derivatives do not. -/
def ripple (n : ℕ) (x : ℝ) := Real.sin (n * x) / n

theorem ripple_bound {n : ℕ} (hn : 0 < n) (x : ℝ) : |ripple n x| ≤ 1 / (n : ℝ) := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ripple, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) pos.le

theorem ripple_uniform : TendstoUniformly ripple (fun _ => 0) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have lim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0, lim.eventually (gt_mem_nhds hε)] with n hn small
  intro x
  rw [Real.dist_eq, zero_sub, abs_neg]
  exact (ripple_bound hn x).trans_lt small

theorem ripple_deriv {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (ripple n) (Real.cos (n * x)) x := by
  have nz : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have d := ((hasDerivAt_id' x).const_mul (n : ℝ)).sin.div_const (n : ℝ)
  rw [mul_one, mul_div_cancel_right₀ _ nz] at d
  exact d

theorem derivative_gap {n : ℕ} (hn : 0 < n) :
    IsGreatest {d | ∃ x : ℝ, |deriv (ripple n) x - deriv (fun _ : ℝ => (0 : ℝ)) x| = d} 1 := by
  constructor
  · exact ⟨0, by simp [(ripple_deriv hn 0).deriv]⟩
  · rintro _ ⟨x, rfl⟩
    simpa [(ripple_deriv hn x).deriv] using Real.abs_cos_le_one ((n : ℝ) * x)

/-- Even at a point of exact output agreement, the input tensions differ
by one for every positive frequency. -/
theorem tension_gap {n : ℕ} (hn : 0 < n) :
    ripple n 0 = 0 ∧ gradient (potential ∘ ripple n) 0 = 1 ∧
    gradient (potential ∘ (fun _ : ℝ => 0)) 0 = 0 := by
  have eq : ripple n 0 = 0 := by simp [ripple]
  refine ⟨eq, ?_, ?_⟩
  · rw [gradient_eq_deriv', ((potential_deriv _).comp 0 (ripple_deriv hn 0)).deriv]
    simp [eq]
  · simp [gradient_eq_deriv', Function.comp_def]

/-- Uniform output accuracy can be arbitrarily high while the input
tension error stays equal to one, with a fixed smooth terminal potential. -/
theorem arbitrary_accuracy {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (∀ x, |ripple n x| < ε) ∧
      |gradient (potential ∘ ripple n) 0 - gradient (potential ∘ (fun _ : ℝ => 0)) 0| = 1 := by
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop 0).and
    (Metric.tendstoUniformly_iff.mp ripple_uniform ε hε)).exists
  obtain ⟨_, a, b⟩ := tension_gap hn
  exact ⟨n, hn, fun x => by simpa [Real.dist_eq] using small x, by rw [a, b]; norm_num⟩

/-- At x = 1 for Mx = 2x and Nx = x, the two terms in 29.6 are 3 and 1.
Their sum is the actual tension error. -/
theorem sharp_linear :
    let N := ContinuousLinearMap.id ℝ ℝ
    let M := (2 : ℝ) • N
    ‖M - N‖ = 1 ∧ ‖gradient potential (M 1)‖ = 3 ∧ ‖N‖ = 1 ∧
      ‖gradient (potential ∘ M) 1 - gradient (potential ∘ N) 1‖ = 4 := by
  intro N M
  have diff : M - N = N := by
    apply ContinuousLinearMap.ext
    intro x
    simp [M, N, two_mul]
  have dM : HasDerivAt M 2 1 := by
    change HasDerivAt (fun x : ℝ => 2 * x) 2 1
    simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2
  have dN : HasDerivAt N 1 1 := hasDerivAt_id' 1
  refine ⟨by rw [diff]; exact ContinuousLinearMap.norm_id, ?_, ContinuousLinearMap.norm_id, ?_⟩
  · norm_num [potential_gradient, M, N, Real.norm_eq_abs]
  · rw [gradient_eq_deriv', gradient_eq_deriv', ((potential_deriv _).comp 1 dM).deriv,
      ((potential_deriv _).comp 1 dN).deriv]
    norm_num [M, N, Real.norm_eq_abs]

private theorem id_of_comp {A B : ℝ →L[ℝ] ℝ}
    (h : B.comp A = ContinuousLinearMap.id ℝ ℝ) : B ∘ A = id := by
  funext x
  rw [Function.comp_apply, ← ContinuousLinearMap.comp_apply, h]
  rfl

/-- At fixed scalar units, the identity and a two-block implementation have
the same input tension, but distinct midpoint states and midpoint tensions. -/
theorem hidden_difference :
    let first := Architecture.Example.block (1/2) 25
    let last := Architecture.Example.block 2 25
    last ∘ first = id ∧ first 1 ≠ (1 : ℝ) ∧
      gradient (potential ∘ (last ∘ first)) 1 = 2 ∧
      gradient (potential ∘ last) (first 1) = 67108864 := by
  intro first last
  obtain ⟨eq, mid, _⟩ := Architecture.Example.fifty_layers 1
  have same : last ∘ first = id := id_of_comp eq
  refine ⟨same, ?_, ?_, ?_⟩
  · norm_num [first, Architecture.Example.block_apply]
  · rw [same, Function.comp_id, potential_gradient]
    norm_num
  · have h : last (first 1) = 1 := by
      simpa only [Function.comp_apply, id_eq] using congrFun same (1 : ℝ)
    have d : HasDerivAt last 33554432 (first 1) := mid
    rw [gradient_eq_deriv', ((potential_deriv _).comp _ d).deriv, h]
    norm_num

end Example
end TST.Architecture.Tension
