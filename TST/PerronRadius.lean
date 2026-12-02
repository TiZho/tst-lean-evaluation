module

public import TST.Cascade
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

namespace TST.PerronRadius

open Matrix Set Filter GraphSpectrum
open scoped Matrix.Norms.Operator Topology ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rho (M : Matrix V V ℝ) : ℝ := gelfandRadius (Complex.ofRealHom.mapMatrix M)

theorem radius_eq (M : Matrix V V ℝ) : Cascade.radius M = ENNReal.ofReal (rho M) :=
  spectrum.spectralRadius_eq_gelfandRadius _

theorem rho_nonneg (M : Matrix V V ℝ) : 0 ≤ rho M := gelfandRadius_nonneg _

theorem rho_smul (t : ℝ) (M : Matrix V V ℝ) : rho (t • M) = |t| * rho M := by
  have eq : Complex.ofRealHom.mapMatrix (t • M) = (t : ℂ) • Complex.ofRealHom.mapMatrix M := by
    ext i j
    change ((t * M i j : ℝ) : ℂ) = (t : ℂ) * (M i j : ℂ)
    exact_mod_cast rfl
  simp [rho, eq, gelfandRadius_smul]

theorem eigen_iff {K : Type*} [Field K] (M : Matrix V V K) (a : K) :
    a ∈ spectrum K M ↔ ∃ x : V → K, x ≠ 0 ∧ M *ᵥ x = a • x := by
  rw [← M.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx, ne⟩ := h.exists_hasEigenvector
    exact ⟨x, ne, Module.End.mem_eigenspace_iff.mp hx⟩
  · rintro ⟨x, ne, hx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, ne⟩

private theorem unit_radius [Nonempty V] (M : Matrix V V ℝ) (pos : Nonnegative M)
    (rad : rho M = 1) : (1:ℝ) ∈ spectrum ℝ M := by
  let A := Complex.ofRealHom.mapMatrix M
  obtain ⟨a, ha, habs⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
  have normA : ‖a‖ = 1 := by
    change (‖a‖₊ : ℝ≥0∞) = Cascade.radius M at habs
    rw [radius_eq, rad] at habs
    simpa using congrArg ENNReal.toReal habs
  obtain ⟨x, nonzero, eig⟩ := (eigen_iff A a).mp ha
  let u := fun i => ‖x i‖
  have subsolution (i : V) : u i ≤ (M *ᵥ u) i := by
    have eq := congrArg (fun v : V → ℂ => ‖v i‖) eig
    change ‖∑ j, A i j * x j‖ = ‖a * x i‖ at eq
    rw [norm_mul, normA, one_mul] at eq
    calc u i = ‖∑ j, A i j * x j‖ := eq.symm
         _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
         _ = _ := by
           change _ = ∑ j, M i j * ‖x j‖
           apply Finset.sum_congr rfl
           intro j _
           change ‖(M i j : ℂ) * x j‖ = _
           simp [abs_of_nonneg (pos i j)]
  by_contra outside
  have unit : IsUnit (1 - M) := by simpa using spectrum.notMem_iff.mp outside
  let inv (t : ℝ) := (1 - t • M)⁻¹
  have cinv : ContinuousAt inv 1 := by
    have cc : ContinuousAt (fun t : ℝ => 1 - t • M) 1 := by fun_prop
    have ci := NormedRing.inverse_continuousAt unit.unit
    rw [unit.unit_spec] at ci
    have inAt : ContinuousAt Ring.inverse (1 - (1:ℝ) • M) := by simpa using! ci
    simpa [inv, Matrix.nonsing_inv_eq_ringInverse, Function.comp_def] using inAt.comp (f := fun t : ℝ => 1 - t • M) (x := 1) cc
  have limit (i : V) : Tendsto (fun t : ℝ => (1-t) * (inv t *ᵥ u) i) (𝓝[<] 1) (𝓝 0) := by
    have cm : ContinuousAt (fun t => (1-t) * (inv t *ᵥ u) i) 1 := by
      have eval : Continuous (fun B : Matrix V V ℝ => (B *ᵥ u) i) :=
        (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
      exact (continuousAt_const.sub continuousAt_id).mul (eval.continuousAt.comp cinv)
    simpa using cm.continuousWithinAt (s := Iio 1) |>.tendsto
  apply nonzero
  ext i
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (limit i)
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] 1 ≤ 𝓝 (1:ℝ))] with t ht ht0
  have stable : Cascade.radius (t • M) < 1 := by
    rwa [radius_eq, ENNReal.ofReal_lt_one, rho_smul, rad, mul_one, abs_of_pos ht0]
  have sub : u ≤ (t • M) *ᵥ u + (1-t) • u := by
    rw [smul_mulVec]
    intro k
    change u k ≤ t * (M *ᵥ u) k + (1-t) * u k
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr (subsolution k))]
  have bound := Cascade.load_bound (M := t • M) (fun k j => mul_nonneg ht0.le (pos k j)) stable sub i
  simpa only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using bound

/-- Pour une matrice réelle positive entrée par entrée au sens large, le
rayon du spectre complexe est lui-même une valeur propre réelle. -/
theorem mem_real_spectrum [Nonempty V] (M : Matrix V V ℝ) (pos : Nonnegative M) :
    rho M ∈ spectrum ℝ M := by
  rcases (rho_nonneg M).eq_or_lt with hz | hp
  · rw [← hz]
    by_contra outside
    have unit : IsUnit M := (spectrum.zero_notMem_iff ℝ).mp outside
    let A := Complex.ofRealHom.mapMatrix M
    obtain ⟨a, ha, habs⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
    change (‖a‖₊ : ℝ≥0∞) = Cascade.radius M at habs
    rw [radius_eq, ← hz] at habs
    have zero : a = 0 := by simpa using habs
    exact spectrum.zero_notMem ℂ (unit.map Complex.ofRealHom.mapMatrix) (zero ▸ ha)
  · let r := rho M
    have scaled := unit_radius (r⁻¹ • M) (fun i j => mul_nonneg (inv_nonneg.mpr hp.le) (pos i j))
      (by rw [rho_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
    obtain ⟨x, ne, hx⟩ := (eigen_iff _ _).mp scaled
    apply (eigen_iff _ _).mpr
    refine ⟨x, ne, ?_⟩
    rw [smul_mulVec, one_smul] at hx
    simpa [smul_smul, hp.ne', r] using congrArg (fun y : V → ℝ => r • y) hx

/-- Majoration de toute valeur propre réelle par le rayon spectral complexe. -/
theorem eigen_le_rho (M : Matrix V V ℝ) {a : ℝ} (eig : a ∈ spectrum ℝ M) : a ≤ rho M := by
  have complexEig : (a : ℂ) ∈ spectrum ℂ (Complex.ofRealHom.mapMatrix M) := by
    obtain ⟨v, nv, hv⟩ := (eigen_iff _ _).mp eig
    refine (eigen_iff _ _).mpr ⟨fun i => (v i : ℂ), ?_, ?_⟩
    · intro h
      apply nv
      ext i
      simpa using congrFun h i
    · ext i
      change ∑ j, (M i j : ℂ) * (v j : ℂ) = (a : ℂ) * (v i : ℂ)
      exact_mod_cast congrFun hv i
  have le : (‖(a : ℂ)‖₊ : ℝ≥0∞) ≤ Cascade.radius M := by
    unfold Cascade.radius
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le _ complexEig le_rfl
  rw [radius_eq] at le
  have realLe := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) le
  exact (le_abs_self a).trans (by simpa [ENNReal.toReal_ofReal (rho_nonneg M)] using realLe)

end TST.PerronRadius
