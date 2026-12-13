module

public import TST.LayerGain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace TST.Architecture
open Finset Module

section Split
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Embed the smaller space without changing norms. An arbitrary injection
selects a subspace, then orthonormal coordinates supply the isometry. -/
theorem isometry_of_width (h : finrank ℝ Y ≤ finrank ℝ Z) :
    Nonempty (Y →ₗᵢ[ℝ] Z) := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  have dim := LinearMap.finrank_range_of_inj hf
  let e := (stdOrthonormalBasis ℝ Y).repr.trans
    ((stdOrthonormalBasis ℝ (LinearMap.range f)).reindex (finCongr dim)).repr.symm
  exact ⟨(LinearMap.range f).subtypeₗᵢ.comp e.toLinearIsometry⟩

/-- Split off one output layer of budget g. The remaining map has no
larger rank and its norm is bounded by the remaining budget b. -/
theorem split_last (M : X →L[ℝ] Z) (width : rank M ≤ finrank ℝ Y)
    {b g : ℝ} (hg : 0 < g) (budget : ‖M‖ ≤ b * g) :
    ∃ (A : X →L[ℝ] Y) (B : Y →L[ℝ] Z),
      B.comp A = M ∧ rank A ≤ rank M ∧ ‖A‖ ≤ b ∧ ‖B‖ ≤ g := by
  let S := LinearMap.range M.toLinearMap
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  obtain ⟨e⟩ := isometry_of_width (Y := S) (Z := Y) width
  let J := e.toContinuousLinearMap
  let D := S.subtypeL.comp J.adjoint
  have left (u : S) : D (J u) = (u : Z) := by
    change S.subtypeL ((J.adjoint.comp J) u) = _
    rw [show J.adjoint.comp J = 1 from e.adjoint_comp_self]
    rfl
  have normD : ‖D‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖J.adjoint y‖ ≤ _
    have adj : ‖J.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact e.norm_toContinuousLinearMap_le
    exact (J.adjoint.le_opNorm y).trans (mul_le_mul_of_nonneg_right adj (norm_nonneg _))
  let R : X →L[ℝ] S := M.rangeRestrict
  refine ⟨J.comp (g⁻¹ • R), g • D, ?_, rank_through _ _, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change g • D (J (g⁻¹ • R x)) = M x
    rw [left, Submodule.coe_smul_of_tower, smul_inv_smul₀ hg.ne']
    rfl
  · have hb := (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans budget) hg)
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    change ‖e (g⁻¹ • R x)‖ ≤ _
    rw [e.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le),
      inv_mul_le_iff₀ hg, ← mul_assoc, mul_comm g]
    exact (M.le_opNorm x).trans (mul_le_mul_of_nonneg_right budget (norm_nonneg x))
  · rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact mul_le_of_le_one_right hg.le normD

end Split

section Layers
variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {L : ℕ} {g : ℕ → ℝ}

/-- The depth-L chain depends only on the first L maps. -/
theorem chain_congr {W V : ∀ i, E i →L[ℝ] E (i+1)} (eq : ∀ i < L, W i = V i) :
    chain W L = chain V L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [chain, chain, eq n (Nat.lt_succ_self _), ih (fun i hi => eq i (Nat.lt_succ_of_lt hi))]

/-- Free layers with specified dimensions, measured in fixed Euclidean norms. -/
def Realizes (M : E 0 →L[ℝ] E L) (g : ℕ → ℝ) : Prop :=
  ∃ W : ∀ i, E i →L[ℝ] E (i+1), chain W L = M ∧ ∀ i < L, ‖W i‖ ≤ g i

variable [∀ i, FiniteDimensional ℝ (E i)]

/-- Sufficiency by induction on depth. Only internal widths must be checked. -/
theorem realize_of_bounds (hL : 0 < L) (M : E 0 →L[ℝ] E L)
    (pos : ∀ i < L, 0 < g i) (wide : ∀ i, 0 < i → i < L → rank M ≤ finrank ℝ (E i))
    (budget : ‖M‖ ≤ ∏ i ∈ range L, g i) : Realizes M g := by
  induction L with
  | zero => exact (lt_irrefl _ hL).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨Function.update (fun i => (0 : E i →L[ℝ] E (i+1))) 0 M, ?_, ?_⟩
      · rw [chain, Function.update_self, chain, ContinuousLinearMap.comp_id]
      · intro i hi
        have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        subst i
        rw [Function.update_self]
        simpa using budget
    have hn' := Nat.pos_of_ne_zero hn
    rw [prod_range_succ] at budget
    obtain ⟨A, B, eq, small, normA, normB⟩ :=
      split_last M (wide n hn' (Nat.lt_succ_self _)) (pos n (Nat.lt_succ_self _)) budget
    obtain ⟨W, product, cap⟩ := ih hn' A (fun i hi => pos i (Nat.lt_succ_of_lt hi))
      (fun i lo hi => small.trans (wide i lo (Nat.lt_succ_of_lt hi))) normA
    have unchanged : chain (Function.update W n B) n = chain W n :=
      chain_congr (fun _ hi => Function.update_of_ne hi.ne _ _)
    refine ⟨Function.update W n B, ?_, ?_⟩
    · rw [chain, Function.update_self, unchanged, product, eq]
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · rw [Function.update_self]
        exact normB
      · rw [Function.update_of_ne lt.ne]
        exact cap i lt

/-- Theorem 29.3. The minimum includes both endpoint dimensions. -/
theorem realization_iff (hL : 0 < L) (M : E 0 →L[ℝ] E L) (pos : ∀ i < L, 0 < g i) :
    Realizes M g ↔
      rank M ≤ (range (L+1)).inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun i => finrank ℝ (E i)) ∧ ‖M‖ ≤ ∏ i ∈ range L, g i := by
  constructor
  · rintro ⟨W, rfl, cap⟩
    exact ⟨le_inf' _ _ (fun i hi => width_bound W (Nat.le_of_lt_succ (mem_range.mp hi))),
      norm_le_budget W L g cap⟩
  · rintro ⟨width, budget⟩
    refine realize_of_bounds hL M pos (fun i _ hi => width.trans ?_) budget
    exact inf'_le _ (mem_range.mpr (Nat.lt_succ_of_lt hi))

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- If the external norm exhausts a positive product of budgets, every
local norm must exhaust its own budget. -/
theorem tight_gains (W : ∀ i, E i →L[ℝ] E (i+1)) (pos : 0 < ‖chain W L‖)
    (cap : ∀ i < L, ‖W i‖ ≤ g i) (tight : ‖chain W L‖ = ∏ i ∈ range L, g i) :
    ∀ i < L, ‖W i‖ = g i := by
  have lower := norm_chain W L
  have all : ∀ i ∈ range L, 0 < ‖W i‖ := by
    intro i hi
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (prod_ne_zero_iff.mp
      (pos.trans_le lower).ne' i hi))
  intro i hi
  refine (cap i hi).eq_or_lt.resolve_right (fun lt => ?_)
  have strict := prod_lt_prod₀ all (fun j hj => cap j (mem_range.mp hj))
    ⟨i, mem_range.mpr hi, lt⟩
  exact strict.not_ge (tight.ge.trans lower)

/-- Common fraction of local budgets in the balanced realization. -/
def fraction (M : E 0 →L[ℝ] E L) (g : ℕ → ℝ) :=
  (‖M‖ / ∏ i ∈ range L, g i) ^ (L : ℝ)⁻¹

omit [∀ i, FiniteDimensional ℝ (E i)] in
theorem fraction_pow (hL : 0 < L) (M : E 0 →L[ℝ] E L) (pos : ∀ i < L, 0 < g i) :
    (∏ i ∈ range L, g i) * fraction M g ^ L = ‖M‖ := by
  have hG := prod_pos (s := range L) (f := g) (fun i hi => pos i (mem_range.mp hi))
  rw [fraction, Real.rpow_inv_natCast_pow (div_nonneg (norm_nonneg _) hG.le) hL.ne',
    mul_div_cancel₀ _ hG.ne']

omit [∀ i, FiniteDimensional ℝ (E i)] in
theorem fraction_le_one (M : E 0 →L[ℝ] E L) (pos : ∀ i < L, 0 < g i)
    (budget : ‖M‖ ≤ ∏ i ∈ range L, g i) : fraction M g ≤ 1 := by
  have hG := prod_pos (s := range L) (f := g) (fun i hi => pos i (mem_range.mp hi))
  exact Real.rpow_le_one (div_nonneg (norm_nonneg _) hG.le)
    ((div_le_one hG).mpr budget) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The factor norms in the manuscript can be attained without a singular
value decomposition. Rescale the budgets to equality, then use tightness. -/
theorem balanced_realization (hL : 0 < L) (M : E 0 →L[ℝ] E L)
    (pos : ∀ i < L, 0 < g i) (wide : ∀ i, 0 < i → i < L → rank M ≤ finrank ℝ (E i)) :
    ∃ W : ∀ i, E i →L[ℝ] E (i+1), chain W L = M ∧
      ∀ i < L, ‖W i‖ = g i * fraction M g := by
  by_cases z : M = 0
  · subst M
    refine ⟨fun _ => 0, ?_, ?_⟩
    · cases L with
      | zero => exact (lt_irrefl _ hL).elim
      | succ n => rw [chain, ContinuousLinearMap.zero_comp]
    · have nz : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      intro i _
      simp [fraction, Real.zero_rpow (inv_ne_zero nz)]
  have mp := norm_pos_iff.mpr z
  have hG := prod_pos (s := range L) (f := g) (fun i hi => pos i (mem_range.mp hi))
  let b := fun i => g i * fraction M g
  have hb (i) (hi : i < L) : 0 < b i :=
    mul_pos (pos i hi) (Real.rpow_pos_of_pos (div_pos mp hG) _)
  have exactBudget : ‖M‖ = ∏ i ∈ range L, b i := by
    unfold b
    rw [prod_mul_distrib, prod_const, card_range, fraction_pow hL M pos]
  obtain ⟨W, eq, cap⟩ := realize_of_bounds hL M hb wide exactBudget.le
  exact ⟨W, eq, tight_gains W (by rw [eq]; exact mp) cap (by rw [eq, exactBudget])⟩

/-- Maximal utilization, for positive and possibly unequal local capacities. -/
def relativePeak (hL : 0 < L) (W : ∀ i, E i →L[ℝ] E (i+1)) (g : ℕ → ℝ) :=
  (range L).sup' (nonempty_range_iff.mpr hL.ne') fun i => ‖W i‖ / g i

section PeakBounds
omit [∀ i, FiniteDimensional ℝ (E i)]

variable (hL : 0 < L) (W : ∀ i, E i →L[ℝ] E (i+1))

theorem layer_le_peak (pos : ∀ i < L, 0 < g i) (i : ℕ) (hi : i < L) :
    ‖W i‖ ≤ g i * relativePeak hL W g := by
  rw [mul_comm, ← div_le_iff₀ (pos i hi)]
  exact le_sup' (fun j => ‖W j‖ / g j) (mem_range.mpr hi)

theorem fraction_lower (pos : ∀ i < L, 0 < g i) :
    fraction (chain W L) g ≤ relativePeak hL W g := by
  have hG := prod_pos (s := range L) (f := g) (fun i hi => pos i (mem_range.mp hi))
  have peak : 0 ≤ relativePeak hL W g :=
    (div_nonneg (norm_nonneg (W 0)) (pos 0 hL).le).trans
      (le_sup' (fun i => ‖W i‖ / g i) (mem_range.mpr hL))
  have posF : 0 ≤ fraction (chain W L) g :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) hG.le) _
  apply (pow_le_pow_iff_left₀ posF peak hL.ne').mp
  apply le_of_mul_le_mul_left _ hG
  rw [fraction_pow hL _ pos]
  have bound := norm_le_budget W L (fun i => g i * relativePeak hL W g)
    (layer_le_peak hL W pos)
  rwa [prod_mul_distrib, prod_const, card_range] at bound

/-- Rigidity of optimal gains. At the minimum every layer uses the same
fraction of its own capacity. This does not imply uniqueness of the maps. -/
theorem optimal_iff_balanced (pos : ∀ i < L, 0 < g i) :
    relativePeak hL W g = fraction (chain W L) g ↔
      ∀ i < L, ‖W i‖ = g i * fraction (chain W L) g := by
  constructor
  · intro eq
    have cap (i) (hi : i < L) : ‖W i‖ ≤ g i * fraction (chain W L) g := by
      rw [← eq]
      exact layer_le_peak hL W pos i hi
    rcases (norm_nonneg (chain W L)).eq_or_lt with z | nz
    · have zero : fraction (chain W L) g = 0 := by
        have h : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
        rw [fraction, ← z, zero_div, Real.zero_rpow (inv_ne_zero h)]
      intro i hi
      exact le_antisymm (cap i hi) (by rw [zero, mul_zero]; exact norm_nonneg _)
    · apply tight_gains W nz cap
      rw [prod_mul_distrib, prod_const, card_range, fraction_pow hL _ pos]
  · intro eq
    refine le_antisymm (sup'_le _ _ ?_) (fraction_lower hL W pos)
    intro i hi
    have lt := mem_range.mp hi
    rw [eq i lt, mul_comm, mul_div_cancel_right₀ _ (pos i lt).ne']

end PeakBounds

/-- Weighted version of 29.4. The optimum is attained even if it exceeds one. -/
theorem minimum_relative_peak (hL : 0 < L) (M : E 0 →L[ℝ] E L)
    (pos : ∀ i < L, 0 < g i) (wide : ∀ i, 0 < i → i < L → rank M ≤ finrank ℝ (E i)) :
    IsLeast {r | ∃ W, chain W L = M ∧ relativePeak hL W g = r} (fraction M g) := by
  obtain ⟨W, eq, gains⟩ := balanced_realization hL M pos wide
  constructor
  · refine ⟨W, eq, ?_⟩
    rw [← eq] at gains ⊢
    exact (optimal_iff_balanced hL W pos).mpr gains
  · rintro _ ⟨V, rfl, rfl⟩
    exact fraction_lower hL V pos

/-- Corollary 29.4. The least possible maximum local norm is the L-th root
of the external norm, also for the zero transformation. -/
theorem minimum_peak (hL : 0 < L) (M : E 0 →L[ℝ] E L)
    (wide : ∀ i, 0 < i → i < L → rank M ≤ finrank ℝ (E i)) :
    IsLeast {r | ∃ W, chain W L = M ∧
      (range L).sup' (nonempty_range_iff.mpr hL.ne') (fun i => ‖W i‖) = r}
      (‖M‖ ^ (L : ℝ)⁻¹) := by
  simpa [relativePeak, fraction] using
    minimum_relative_peak hL M (g := fun _ => 1) (fun _ _ => zero_lt_one) wide

end Layers

section Depth
open Filter
open scoped Topology

/-- For sufficiently wide chains, adding layers lowers the optimal peak
for an amplifying map but raises it for a nonzero contraction. -/
theorem depth_regimes {m : ℝ} {k n : ℕ} (hk : 0 < k) (lt : k < n) :
    (1 < m → m ^ (n : ℝ)⁻¹ < m ^ (k : ℝ)⁻¹) ∧
    (0 < m → m < 1 → m ^ (k : ℝ)⁻¹ < m ^ (n : ℝ)⁻¹) := by
  have inv : (n : ℝ)⁻¹ < (k : ℝ)⁻¹ :=
    inv_strictAnti₀ (Nat.cast_pos.mpr hk) (Nat.cast_lt.mpr lt)
  exact ⟨fun h => Real.rpow_lt_rpow_of_exponent_lt h inv,
    fun h h' => Real.rpow_lt_rpow_of_exponent_gt h h' inv⟩

theorem peak_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => m ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_def_of_pos hm, mul_zero, Real.exp_zero] using
    (inv.const_mul (Real.log m)).rexp

end Depth
end TST.Architecture
