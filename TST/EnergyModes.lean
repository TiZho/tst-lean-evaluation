module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TST.EnergyModes

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 3.4. La base et les raideurs sont construites par le théorème spectral réel. -/
theorem modal_decomposition [FiniteDimensional ℝ E] {K : E →ₗ[ℝ] E}
    (symm : K.IsSymmetric) (pos : ∀ v ≠ 0, 0 < ⟪v, K v⟫)
    {n : ℕ} (dim : Module.finrank ℝ E = n) (ξ : E) :
    let b := symm.eigenvectorBasis dim
    let κ := symm.eigenvalues dim
    (∀ i, 0 < κ i) ∧ ⟪ξ, K ξ⟫ / 2 = ∑ i, κ i * (b.repr ξ i) ^ 2 / 2 := by
  let b := symm.eigenvectorBasis dim
  constructor
  · intro i
    have h := pos (b i) (b.orthonormal.ne_zero i)
    change 0 < ⟪b i, K (symm.eigenvectorBasis dim i)⟫ at h
    simpa [symm.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b, (symm.eigenvectorBasis dim).orthonormal.norm_eq_one] using h
  · rw [← b.sum_inner_mul_inner ξ (K ξ), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) ξ, ← b.repr_apply_apply, ← b.repr_apply_apply]
    change _ * (symm.eigenvectorBasis dim).repr (K ξ) i / 2 = _
    rw [symm.eigenvectorBasis_apply_self_apply]
    dsimp [b]
    ring

theorem mode_bounds {ι : Type*} [Fintype ι] (κ z : ι → ℝ) (positive : ∀ i, 0 < κ i)
    (i : ι) (C budget : ℝ) :
    0 ≤ κ i * (z i) ^ 2 / 2 ∧
    (κ i * (z i) ^ 2 / 2 < C → |z i| < Real.sqrt (2 * C / κ i)) ∧
    ((∑ j, κ j * (z j) ^ 2 / 2) ≤ budget → |z i| ≤ Real.sqrt (2 * budget / κ i)) := by
  have hn (j : ι) : 0 ≤ κ j * (z j) ^ 2 / 2 := by positivity [positive j]
  refine ⟨hn i, fun h => Real.lt_sqrt_of_sq_lt ?_, fun h => Real.le_sqrt_of_sq_le ?_⟩
  · rw [sq_abs, lt_div_iff₀ (positive i)]
    linarith [mul_comm (κ i) ((z i) ^ 2)]
  · have one := (Finset.single_le_sum (f := fun j => κ j * (z j) ^ 2 / 2)
        (fun j _ => hn j) (Finset.mem_univ i)).trans h
    rw [sq_abs, le_div_iff₀ (positive i)]
    linarith [mul_comm (κ i) ((z i) ^ 2)]

/-- 3.6. Chaque paire d'indices distincts est comptée une fois. -/
theorem resultant {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → E) :
    ‖∑ i, v i‖^2 = (∑ i, ‖v i‖^2) +
      2 * ∑ i, ∑ j, if i < j then ⟪v i, v j⟫ else 0 := by
  let p (i j : ι) := if i < j then ⟪v i, v j⟫ else 0
  have split (i j : ι) : ⟪v i, v j⟫ =
      (if i = j then ‖v i‖^2 else 0) + p i j + p j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [p, h, h.ne, h.not_gt]
    · simp [p]
    · simp [p, h, h.ne', h.not_gt, real_inner_comm]
  have row (i : ι) : ⟪v i, ∑ j, v j⟫ =
      ‖v i‖^2 + (∑ j, p i j) + ∑ j, p j i := by
    rw [inner_sum]
    simp_rw [split, Finset.sum_add_distrib]
    simp
  change _ = _ + 2 * ∑ i, ∑ j, p i j
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [row, Finset.sum_add_distrib]
  have swap : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := Finset.sum_comm
  rw [swap]
  ring

theorem orthogonal_resultant {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → E)
    {a : ℝ} (ha : 0 ≤ a) (sizes : ∀ i, ‖v i‖ = a)
    (orthogonal : ∀ i j, i < j → ⟪v i, v j⟫ = 0) :
    ‖∑ i, v i‖ = a * Real.sqrt (Fintype.card ι) := by
  have pairs (i j : ι) : (if i < j then ⟪v i, v j⟫ else 0) = 0 := by
    split <;> simp_all
  have eq := resultant v
  simp [pairs, sizes] at eq
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  exact eq

theorem codirected_resultant {ι : Type*} [Fintype ι] (v : ι → E) (direction : E)
    (unit : ‖direction‖ = 1) {a : ℝ} (sizes : ∀ i, ‖v i‖ = a)
    (ray : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ v i = c • direction) :
    ‖∑ i, v i‖ = a * Fintype.card ι := by
  by_cases occupied : Nonempty ι
  · obtain ⟨index⟩ := occupied
    have common (i : ι) : v i = v index := by
      obtain ⟨c, hc, hi⟩ := ray i
      obtain ⟨d, hd, hj⟩ := ray index
      have eq := (sizes i).trans (sizes index).symm
      simp [hi, hj, norm_smul, unit, abs_of_nonneg hc, abs_of_nonneg hd] at eq
      rw [hi, hj, eq]
    simp [common, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, sizes, mul_comm]
  · have : IsEmpty ι := not_nonempty_iff.mp occupied
    simp

omit [InnerProductSpace ℝ E] in
theorem opposite_resultant (v : E) : ‖v + -v‖ = 0 := by simp

omit [InnerProductSpace ℝ E] in
theorem coherence_bounds {ι : Type*} [Fintype ι] (v : ι → E)
    (den : 0 < ∑ i, ‖v i‖^2) :
    0 ≤ ‖∑ i, v i‖^2 / (∑ i, ‖v i‖^2) ∧
    ‖∑ i, v i‖^2 / (∑ i, ‖v i‖^2) ≤ Fintype.card ι := by
  refine ⟨div_nonneg (sq_nonneg _) den.le, (div_le_iff₀ den).mpr ?_⟩
  calc
    ‖∑ i, v i‖^2 ≤ (∑ i, ‖v i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖)

end TST.EnergyModes
