module

public import TST.FirstVariation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TST.Distributed
open MeasureTheory Set Matrix

abbrev Mobility (d : ℕ) := Point d → Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

def loss (Ω : Region d) (τ : Scalar d) (M : Mobility d) :=
  ∫ x in Ω.domain, grad τ x ⬝ᵥ (M x *ᵥ grad τ x)

variable {Ω : Region d} {ψ : Density d} {h v : ℝ → Scalar d}
  {t : ℝ} {M : Mobility d} {j : Field d} {s : Scalar d}

/-- Analytic and constitutive assumptions at one time. The variation port
vanishes, but no condition is imposed on the transport port. -/
structure Evolution (Ω : Region d) (ψ : Density d) (h v : ℝ → Scalar d)
    (t : ℝ) (M : Mobility d) (j : Field d) (s : Scalar d) : Prop where
  regular : ∃ U B, Control Ω ψ h v t U B ∧
    ∀ᵐ x ∂volume.restrict Ω.domain, ∀ r ∈ U,
      HasDerivAt (fun z => jet (h z) x) (jet (v r) x) r
  variation : Ω.boundary (v t • gradientPart ψ (h t)) = 0
  transport : Regular Ω (tension ψ (h t)) j
  source : IntegrableOn (fun x => tension ψ (h t) x * s x) Ω.domain
  balance : ∀ x ∈ Ω.domain, v t x = -divergence j x + s x
  flux : ∀ x ∈ Ω.domain, j x = -(M x *ᵥ grad (tension ψ (h t)) x)
  positive : ∀ x ∈ Ω.domain, (M x).PosSemidef

theorem loss_nonneg {τ : Scalar d} (pos : ∀ x ∈ Ω.domain, (M x).PosSemidef) :
    0 ≤ loss Ω τ M := by
  apply setIntegral_nonneg Ω.measurable
  intro x hx
  simpa only [star_trivial] using (pos x hx).dotProduct_mulVec_nonneg (grad τ x)

/-- 42.1. The source and outward transport terms have opposite signs. -/
theorem dissipation (e : Evolution Ω ψ h v t M j s) :
    HasDerivAt (fun r => energy Ω ψ (h r))
      (-loss Ω (tension ψ (h t)) M - Ω.boundary (tension ψ (h t) • j) +
        ∫ x in Ω.domain, tension ψ (h t) x * s x) t := by
  obtain ⟨U, B, c, motion⟩ := e.regular
  apply (energy_rate c motion).congr_deriv
  let τ := tension ψ (h t)
  have changeRate : (∫ x in Ω.domain, τ x * v t x) =
      (∫ x in Ω.domain, τ x * s x - τ x * divergence j x) := by
    apply setIntegral_congr_fun Ω.measurable
    intro x hx
    dsimp only
    rw [e.balance x hx, mul_add, mul_neg, add_comm, sub_eq_add_neg]
  have work : (∫ x in Ω.domain, grad τ x ⬝ᵥ j x) = -loss Ω τ M := by
    rw [loss, ← integral_neg]
    apply setIntegral_congr_fun Ω.measurable
    intro x hx
    dsimp only
    rw [e.flux x hx, dotProduct_neg]
  rw [e.variation, add_zero, changeRate, integral_sub e.source e.transport.left,
    ← green e.transport, work]
  abel

theorem closed_rate (e : Evolution Ω ψ h v t M j 0)
    (noFlux : Ω.boundary (tension ψ (h t) • j) = 0) :
    HasDerivAt (fun r => energy Ω ψ (h r)) (-loss Ω (tension ψ (h t)) M) t := by
  simpa [noFlux] using dissipation e

/-- On an interval of smooth solutions with no source and no boundary power,
the stored energy is nonincreasing, even for a singular mobility. -/
theorem closed_antitone {I : Set ℝ} (interval : Convex ℝ I)
    {A : ℝ → Mobility d} {J : ℝ → Field d}
    (flow : ∀ r ∈ I, Evolution Ω ψ h v r (A r) (J r) 0)
    (noFlux : ∀ r ∈ I, Ω.boundary (tension ψ (h r) • J r) = 0) :
    AntitoneOn (fun r => energy Ω ψ (h r)) I := by
  have rate (r) (hr : r ∈ I) := closed_rate (flow r hr) (noFlux r hr)
  apply antitoneOn_of_deriv_nonpos interval
    (fun r hr => (rate r hr).continuousAt.continuousWithinAt)
    (fun r hr => (rate r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(rate r (interior_subset hr)).deriv]
  exact neg_nonpos.mpr (loss_nonneg (flow r (interior_subset hr)).positive)

end TST.Distributed
