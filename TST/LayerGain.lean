module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.Architecture
open Finset Module

section Metrics
variable {E F E' F' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A normalizer A represents the positive metric P = AᵀA. -/
def metric (A : E ≃L[ℝ] X) (x y : E) := inner ℝ (A x) (A y)

theorem metric_positive (A : E ≃L[ℝ] X) {x : E} (hx : x ≠ 0) : 0 < metric A x x := by
  rw [metric, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (by simpa using hx)) _

/-- The transported form in the new coordinates is T⁻ᵀ P T⁻¹. -/
theorem metric_transport (A : E ≃L[ℝ] X) (T : E ≃L[ℝ] E') (x y : E') :
    metric (T.symm.trans A) x y = metric A (T.symm x) (T.symm y) := rfl

/-- Induced gain in normalized input and output coordinates. -/
def gain (A : E ≃L[ℝ] X) (B : F ≃L[ℝ] Y) (W : E →L[ℝ] F) :=
  ‖B.toContinuousLinearMap.comp (W.comp A.symm.toContinuousLinearMap)‖

theorem gain_le_iff (A : E ≃L[ℝ] X) (B : F ≃L[ℝ] Y) (W : E →L[ℝ] F)
    {g : ℝ} (hg : 0 ≤ g) :
    gain A B W ≤ g ↔ ∀ x, ‖B (W x)‖ ≤ g * ‖A x‖ := by
  rw [gain, ContinuousLinearMap.opNorm_le_iff hg]
  constructor
  · intro h x
    simpa using h (A x)
  · intro h y
    simpa using h (A.symm y)

/-- The choice of square root does not matter if the metric is unchanged. -/
theorem gain_congr (A A' : E ≃L[ℝ] X) (B B' : F ≃L[ℝ] Y) (W : E →L[ℝ] F)
    (hin : metric A = metric A') (hout : metric B = metric B') :
    gain A B W = gain A' B' W := by
  have src (x : E) : ‖A x‖ = ‖A' x‖ := by
    have e := congrFun (congrFun hin x) x
    simp only [metric, real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have dst (y : F) : ‖B y‖ = ‖B' y‖ := by
    have e := congrFun (congrFun hout y) y
    simp only [metric, real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have eq (g : ℝ) (hg : 0 ≤ g) : gain A B W ≤ g ↔ gain A' B' W ≤ g := by
    simp only [gain_le_iff _ _ _ hg, src, dst]
  exact le_antisymm ((eq _ (norm_nonneg _)).mpr le_rfl) ((eq _ (norm_nonneg _)).mp le_rfl)

/-- Proposition 29.1. Change coordinates at both ends and transport both metrics. -/
theorem gain_transport (A : E ≃L[ℝ] X) (B : F ≃L[ℝ] Y) (W : E →L[ℝ] F)
    (T : E ≃L[ℝ] E') (U : F ≃L[ℝ] F') :
    gain (T.symm.trans A) (U.symm.trans B)
      (U.toContinuousLinearMap.comp (W.comp T.symm.toContinuousLinearMap)) = gain A B W := by
  unfold gain
  congr 1
  ext x
  simp

/-- Keeping the ordinary norm after a rescaling can assign any positive gain
to the first factor of the identity. -/
theorem scalar_redistribution {a : ℝ} (ha : 0 < a) :
    ∃ W V : ℝ →L[ℝ] ℝ, V.comp W = ContinuousLinearMap.id ℝ ℝ ∧ ‖W‖ = a ∧ ‖V‖ = a⁻¹ := by
  let e := ContinuousLinearMap.id ℝ ℝ
  refine ⟨a • e, a⁻¹ • e, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    simp [e, ha.ne']
  · rw [norm_smul, Real.norm_of_nonneg ha.le, ContinuousLinearMap.norm_id, mul_one]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ContinuousLinearMap.norm_id, mul_one]

end Metrics

section Rank
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def rank (M : E →L[ℝ] F) := finrank ℝ (LinearMap.range M.toLinearMap)

/-- A cut must carry the entire transformation, including any bypass. -/
theorem rank_comp [FiniteDimensional ℝ F] (V : F →L[ℝ] G) (W : E →L[ℝ] F) :
    rank (V.comp W) ≤ rank W := by
  change finrank ℝ (LinearMap.range (V.toLinearMap.comp W.toLinearMap)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem rank_through [FiniteDimensional ℝ F] (V : F →L[ℝ] G) (W : E →L[ℝ] F) :
    rank (V.comp W) ≤ finrank ℝ F :=
  (rank_comp V W).trans (Submodule.finrank_le _)

end Rank

section Chain
variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Only indices i < L are used for depth L. Each layer has its own domain and codomain. -/
def chain (W : ∀ i, E i →L[ℝ] E (i+1)) : (L : ℕ) → E 0 →L[ℝ] E L
  | 0 => ContinuousLinearMap.id ℝ (E 0)
  | n+1 => (W n).comp (chain W n)

variable (W : ∀ i, E i →L[ℝ] E (i+1))

/-- Theorem 29.2. The external gain is bounded by the product of the budgets. -/
theorem norm_le_budget (L : ℕ) (g : ℕ → ℝ) (cap : ∀ i < L, ‖W i‖ ≤ g i) :
    ‖chain W L‖ ≤ ∏ i ∈ range L, g i := by
  induction L with
  | zero =>
    rw [chain, range_zero, prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    have hn := cap n (Nat.lt_succ_self _)
    rw [chain, prod_range_succ, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hn (ih fun i hi => cap i (Nat.lt_succ_of_lt hi))
        (norm_nonneg _) ((norm_nonneg _).trans hn))

theorem norm_chain (L : ℕ) : ‖chain W L‖ ≤ ∏ i ∈ range L, ‖W i‖ :=
  norm_le_budget W L (fun i => ‖W i‖) fun _ _ => le_rfl

theorem uniform_gain (L : ℕ) {g : ℝ} (cap : ∀ i < L, ‖W i‖ ≤ g) :
    ‖chain W L‖ ≤ g ^ L := by
  simpa using norm_le_budget W L (fun _ => g) cap

/-- Rounding up is required since depth is an integer. -/
theorem depth_lower (L : ℕ) {g : ℝ} (hg : 1 < g) (cap : ∀ i < L, ‖W i‖ ≤ g)
    (amplifies : 1 < ‖chain W L‖) :
    ⌈Real.log ‖chain W L‖ / Real.log g⌉₊ ≤ L := by
  rw [Nat.ceil_le, div_le_iff₀ (Real.log_pos hg), ← Real.log_pow]
  exact Real.log_le_log (zero_lt_one.trans amplifies) (uniform_gain W L cap)

section Width
variable [∀ i, FiniteDimensional ℝ (E i)]

/-- The rank can only decrease after any prefix. -/
theorem rank_prefix {k L : ℕ} (hk : k ≤ L) : rank (chain W L) ≤ rank (chain W k) := by
  induction L, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [chain]
    exact (rank_comp _ _).trans ih

theorem width_bound {k L : ℕ} (hk : k ≤ L) : rank (chain W L) ≤ finrank ℝ (E k) :=
  (rank_prefix W hk).trans (Submodule.finrank_le _)

/-- Theorem 29.2. Simultaneous width and gain bounds for all internal layers. -/
theorem chain_bounds (L : ℕ) (hL : 2 ≤ L) :
    rank (chain W L) ≤ (Ico 1 L).inf' (nonempty_Ico.mpr hL) (fun k => finrank ℝ (E k)) ∧
    ‖chain W L‖ ≤ ∏ i ∈ range L, ‖W i‖ := by
  refine ⟨le_inf' _ _ (fun k hk => ?_), norm_chain W L⟩
  exact width_bound W (mem_Ico.mp hk).2.le

end Width

/-- Forward states for a nonlinear network. -/
def forward (f : ∀ i, E i → E (i+1)) : (L : ℕ) → E 0 → E L
  | 0 => id
  | n+1 => f n ∘ forward f n

variable (f : ∀ i, E i → E (i+1))

/-- Each layer derivative is evaluated on the trajectory of x. -/
def jacobian (x : E 0) (i : ℕ) := fderiv ℝ (f i) (forward f i x)

def SmoothAlong (L : ℕ) (x : E 0) : Prop :=
  ∀ i < L, DifferentiableAt ℝ (f i) (forward f i x)

theorem forward_deriv {L : ℕ} {x : E 0} (hf : SmoothAlong f L x) :
    HasFDerivAt (forward f L) (chain (jacobian f x) L) x := by
  induction L with
  | zero => exact hasFDerivAt_id x
  | succ n ih =>
    rw [forward, chain]
    exact (hf n (Nat.lt_succ_self _)).hasFDerivAt.comp x
      (ih fun i hi => hf i (Nat.lt_succ_of_lt hi))

theorem jacobian_gain {L : ℕ} {x : E 0} (hf : SmoothAlong f L x) :
    ‖fderiv ℝ (forward f L) x‖ ≤ ∏ i ∈ range L, ‖jacobian f x i‖ := by
  rw [(forward_deriv f hf).fderiv]
  exact norm_chain _ _

theorem jacobian_width [∀ i, FiniteDimensional ℝ (E i)] {L k : ℕ} {x : E 0}
    (hf : SmoothAlong f L x) (hk : k ≤ L) :
    rank (fderiv ℝ (forward f L) x) ≤ finrank ℝ (E k) := by
  rw [(forward_deriv f hf).fderiv]
  exact width_bound _ hk

/-- Uniform control over a convex input set gives a bound on output differences. -/
theorem forward_lipschitz {L : ℕ} {S : Set (E 0)} {G : ℝ} (conv : Convex ℝ S)
    (hf : ∀ x ∈ S, SmoothAlong f L x)
    (cap : ∀ x ∈ S, (∏ i ∈ range L, ‖jacobian f x i‖) ≤ G)
    {x y : E 0} (hx : x ∈ S) (hy : y ∈ S) :
    ‖forward f L y - forward f L x‖ ≤ G * ‖y - x‖ :=
  conv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (forward_deriv f (hf z hz)).differentiableAt)
    (fun z hz => (jacobian_gain f (hf z hz)).trans (cap z hz)) hx hy

end Chain

namespace Example

/-- A scalar block of n successive linear layers with common multiplier a. -/
def block (a : ℝ) (n : ℕ) : ℝ →L[ℝ] ℝ :=
  chain (E := fun _ => ℝ) (fun _ => a • ContinuousLinearMap.id ℝ ℝ) n

theorem block_apply (a : ℝ) (n : ℕ) (x : ℝ) : block a n x = a ^ n * x := by
  induction n with
  | zero => simp [block, chain]
  | succ n ih =>
    change a * block a n x = _
    rw [ih, pow_succ', mul_assoc]

theorem block_deriv (a : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (block a n) (a ^ n) x := by
  have eq : ⇑(block a n) = fun y => a ^ n * y := funext (block_apply a n)
  rw [eq]
  simpa using (hasDerivAt_id' x).const_mul (a ^ n)

theorem balanced_blocks (n : ℕ) (x : ℝ) :
    (block 2 n).comp (block (1/2) n) = ContinuousLinearMap.id ℝ ℝ ∧
    HasDerivAt ((block 2 n) ∘ (block (1/2) n)) 1 x := by
  have eq : (block 2 n).comp (block (1/2) n) = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply, block_apply, block_apply, ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨eq, ?_⟩
  change HasDerivAt (⇑((block 2 n).comp (block (1/2) n))) 1 x
  rw [eq]
  exact hasDerivAt_id' x

/-- With fixed scalar units and terminal potential H(y)=y, the last 25
layers amplify the derivative at the midpoint. The whole 50-layer map is
the identity, so its input derivative is exactly one. -/
theorem fifty_layers (x : ℝ) :
    (block 2 25).comp (block (1/2) 25) = ContinuousLinearMap.id ℝ ℝ ∧
    HasDerivAt (block 2 25) 33554432 (block (1/2) 25 x) ∧
    HasDerivAt ((block 2 25) ∘ (block (1/2) 25)) 1 x := by
  obtain ⟨eq, d⟩ := balanced_blocks 25 x
  refine ⟨eq, ?_, d⟩
  rw [show (33554432 : ℝ) = 2 ^ 25 by norm_num]
  exact block_deriv _ _ _

end Example
end TST.Architecture
