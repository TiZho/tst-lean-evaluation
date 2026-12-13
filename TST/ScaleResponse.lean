module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Scaling
open Module
open scoped Pointwise

variable {X Y U V O W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup O] [Module ℂ O] [AddCommGroup W] [Module ℂ W]

/-- Linearized systems, with independent feedthrough. -/
structure System (X U O : Type*) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup O] [Module ℂ O] where
  A : End ℂ X
  B : U →ₗ[ℂ] X
  C : X →ₗ[ℂ] O
  F : U →ₗ[ℂ] O

variable (S : System X U O) (D : X ≃ₗ[ℂ] Y) (P : U ≃ₗ[ℂ] V) (N : O ≃ₗ[ℂ] W)

def rescale (c : ℂˣ) : System Y V W where
  A := c • D.conjAlgEquiv ℂ S.A
  B := (c.val : ℂ) • (D.toLinearMap ∘ₗ S.B ∘ₗ P.symm.toLinearMap)
  C := N.toLinearMap ∘ₗ S.C ∘ₗ D.symm.toLinearMap
  F := N.toLinearMap ∘ₗ S.F ∘ₗ P.symm.toLinearMap

def transfer (s : ℂ) : U →ₗ[ℂ] O :=
  S.C ∘ₗ resolvent S.A s ∘ₗ S.B + S.F

def normalized (c : ℂˣ) (s : ℂ) : U →ₗ[ℂ] O :=
  N.symm.toLinearMap ∘ₗ transfer (rescale S D P N c) s ∘ₗ P.toLinearMap

theorem spectrum_scale (c : ℂˣ) :
    spectrum ℂ (rescale S D P N c).A = c • spectrum ℂ S.A := by
  simp only [rescale, spectrum.unit_smul_eq_smul, AlgEquiv.spectrum_eq]

theorem resolvent_scale (c : ℂˣ) (s : ℂ) :
    c • resolvent (rescale S D P N c).A (c • s : ℂ) =
      D.conjAlgEquiv ℂ (resolvent S.A s) := by
  rw [spectrum.units_smul_resolvent]
  simp only [rescale, inv_smul_smul]
  unfold resolvent
  rw [map_ringInverse, map_sub, AlgEquiv.commutes]

/-- The factor on the input matrix cancels the inverse time factor of the
resolvent. The physical transfer is evaluated away from the spectrum. -/
theorem transfer_scale (c : ℂˣ) (s : ℂ) :
    normalized S D P N c (c • s : ℂ) = transfer S s := by
  have eq := resolvent_scale S D P N c s
  rw [Units.smul_def] at eq
  ext u
  change N.symm (N (S.C (D.symm
    (resolvent (rescale S D P N c).A (c • s : ℂ)
      (c.val • D (S.B (P.symm (P u))))))) + N (S.F (P.symm (P u)))) = _
  rw [P.symm_apply_apply, map_smul, ← LinearMap.smul_apply, eq,
    LinearEquiv.conjAlgEquiv_apply]
  simp [transfer]

/-- A fixed gain functional (for example an operator norm), on frequencies
where the resolvent exists. This does not assume a maximizer exists. -/
def Peak (σ : Set ℂ) (G : ℂ → U →ₗ[ℂ] O) (gain : (U →ₗ[ℂ] O) → ℝ)
    (ω b : ℝ) : Prop :=
  0 ≤ ω ∧ Complex.I * ω ∉ σ ∧ gain (G (Complex.I * ω)) = b ∧
    ∀ v : ℝ, 0 ≤ v → Complex.I * v ∉ σ → gain (G (Complex.I * v)) ≤ b

def clock {a : ℝ} (ha : 0 < a) : ℂˣ :=
  Units.mk0 (a : ℂ) (Complex.ofReal_ne_zero.mpr ha.ne')

theorem resonance_scale {a : ℝ} (ha : 0 < a) (gain : (U →ₗ[ℂ] O) → ℝ) (ω b : ℝ) :
    Peak (spectrum ℂ (rescale S D P N (clock ha)).A)
        (normalized S D P N (clock ha)) gain (a * ω) b ↔
      Peak (spectrum ℂ S.A) (transfer S) gain ω b := by
  have freq (v : ℝ) : Complex.I * ↑(a * v) = clock ha • (Complex.I * v : ℂ) := by
    rw [Complex.ofReal_mul, Units.smul_def]
    change Complex.I * ((a : ℂ) * v) = (a : ℂ) * (Complex.I * v)
    ring
  have ok (v : ℝ) : Complex.I * ↑(a * v) ∉ spectrum ℂ (rescale S D P N (clock ha)).A ↔
      Complex.I * v ∉ spectrum ℂ S.A := by
    rw [freq, rescale, spectrum.smul_mem_smul_iff, AlgEquiv.spectrum_eq]
  have response (v : ℝ) : normalized S D P N (clock ha) (Complex.I * ↑(a * v)) =
      transfer S (Complex.I * v) := by rw [freq, transfer_scale]
  unfold Peak
  rw [mul_nonneg_iff_of_pos_left ha, ok, response]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro best v hv reg
    simpa only [response] using best (a * v) (mul_nonneg ha.le hv) ((ok v).mpr reg)
  · intro best v hv reg
    have allowed := (ok (v / a)).mp (by rwa [mul_div_cancel₀ _ ha.ne'])
    have h := best (v / a) (div_nonneg hv ha.le) allowed
    rwa [← response, mul_div_cancel₀ _ ha.ne'] at h

end TST.Scaling
