module

public import TST.GraphSpectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace TST.Cascade

open Matrix Finset GraphSpectrum
open scoped Matrix.Norms.Operator ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Le spectre est pris sur la complexification, y compris pour les gains réels. -/
noncomputable def radius (M : Matrix V V ℝ) :=
  spectralRadius ℂ (Complex.ofRealHom.mapMatrix M)

theorem powers_summable {M : Matrix V V ℝ} (stable : radius M < 1) :
    Summable fun n : ℕ => M ^ n := by
  let A := Complex.ofRealHom.mapMatrix M
  have small : gelfandRadius A < 1 := by
    simpa [radius, spectrum.spectralRadius_eq_gelfandRadius, A, ENNReal.ofReal_lt_one] using stable
  obtain ⟨r, hr, hr1⟩ := exists_between small
  obtain ⟨C, _, bound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
    ((gelfandRadius_nonneg A).trans hr.le) hr1).mul_left C)
  intro n
  have h := (Matrix.norm_apply_le_linfty_opNorm (A ^ n) i j).trans (bound n)
  have eq : A ^ n = Complex.ofRealHom.mapMatrix (M ^ n) := (map_pow _ _ _).symm
  rw [eq] at h
  change ‖((M ^ n) i j : ℂ)‖ ≤ _ at h
  simpa using h

private theorem entry_sum {M : Matrix V V ℝ} (hs : Summable fun n : ℕ => M ^ n) (i j : V) :
    (∑' n : ℕ, M ^ n) i j = ∑' n : ℕ, (M ^ n) i j :=
  (Pi.hasSum.mp (Pi.hasSum.mp hs.hasSum i) j).tsum_eq.symm

private theorem sum_nonnegative {M : Matrix V V ℝ} (h : Nonnegative M)
    (hs : Summable fun n : ℕ => M ^ n) : Nonnegative (∑' n : ℕ, M ^ n) := by
  intro i j
  rw [entry_sum hs i j]
  exact tsum_nonneg fun n => pow_nonnegative h n i j

/-- 5.5. Série de Neumann et positivité entrée par entrée. -/
theorem positive_resolvent {M : Matrix V V ℝ} (h : Nonnegative M) (stable : radius M < 1) :
    HasSum (fun n : ℕ => M ^ n) (1 - M)⁻¹ ∧ Nonnegative (1 - M)⁻¹ := by
  have hs := powers_summable stable
  rw [Matrix.inv_eq_left_inv hs.tsum_pow_mul_one_sub]
  exact ⟨hs.hasSum, sum_nonnegative h hs⟩

private theorem fixed_iff {M : Matrix V V ℝ} (hs : Summable fun n : ℕ => M ^ n) (v b : V → ℝ) :
    v = M *ᵥ v + b ↔ v = (1 - M)⁻¹ *ᵥ b := by
  have left := hs.tsum_pow_mul_one_sub
  have right := hs.one_sub_mul_tsum_pow
  rw [Matrix.inv_eq_left_inv left]
  have balance : v = M *ᵥ v + b ↔ (1 - M) *ᵥ v = b := by
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add, add_comm]
  rw [balance]
  constructor
  · intro eq
    rw [← eq, mulVec_mulVec, left, one_mulVec]
  · intro eq
    rw [eq, mulVec_mulVec, right, one_mulVec]

theorem load_solution {M : Matrix V V ℝ} (stable : radius M < 1) (v b : V → ℝ) :
    v = M *ᵥ v + b ↔ v = (1 - M)⁻¹ *ᵥ b := fixed_iff (powers_summable stable) v b

theorem load_bound {M : Matrix V V ℝ} (h : Nonnegative M) (stable : radius M < 1)
    {v b : V → ℝ} (subsolution : v ≤ M *ᵥ v + b) : v ≤ (1 - M)⁻¹ *ᵥ b := by
  have balance : (1 - M) *ᵥ v ≤ b := by
    rw [sub_mulVec, one_mulVec]
    exact fun i => by have hi := subsolution i; simp only [Pi.add_apply] at hi; exact sub_le_iff_le_add.mpr (by linarith)
  have le := gain_mono (positive_resolvent h stable).2 balance
  have left := (powers_summable stable).tsum_pow_mul_one_sub
  simpa only [mulVec_mulVec, Matrix.inv_eq_left_inv left, left, one_mulVec] using le

/-- 5.7. La convergence du petit réseau est obtenue par domination. -/
theorem robust_envelope {M N : Matrix V V ℝ} (hM : Nonnegative M)
    (upper : ∀ i j, M i j ≤ N i j) (stable : radius N < 1) {b c : V → ℝ}
    (hb : 0 ≤ b) (hbc : b ≤ c) : (1 - M)⁻¹ *ᵥ b ≤ (1 - N)⁻¹ *ᵥ c := by
  have hN : Nonnegative N := fun i j => (hM i j).trans (upper i j)
  have dom (n : ℕ) (i j : V) : (M ^ n) i j ≤ (N ^ n) i j := by
    induction n generalizing i j with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact sum_le_sum fun k _ => mul_le_mul (ih i k) (upper k j) (hM k j) (pow_nonnegative hN n i k)
  have hs := powers_summable stable
  have small : Summable fun n : ℕ => M ^ n := Pi.summable.mpr fun i => Pi.summable.mpr fun j =>
    Summable.of_nonneg_of_le (fun n => pow_nonnegative hM n i j) (fun n => dom n i j)
      (Pi.summable.mp (Pi.summable.mp hs i) j)
  have entry (i j : V) : (1 - M)⁻¹ i j ≤ (1 - N)⁻¹ i j := by
    rw [Matrix.inv_eq_left_inv small.tsum_pow_mul_one_sub, Matrix.inv_eq_left_inv hs.tsum_pow_mul_one_sub,
      entry_sum small i j, entry_sum hs i j]
    exact (Pi.summable.mp (Pi.summable.mp small i) j).tsum_le_tsum (fun n => dom n i j)
      (Pi.summable.mp (Pi.summable.mp hs i) j)
  intro i
  exact sum_le_sum fun j _ => mul_le_mul (entry i j) (hbc j) (hb j) ((positive_resolvent hN stable).2 i j)

end TST.Cascade
