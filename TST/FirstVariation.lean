module

public import TST.SpatialFlux
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TST.Distributed
open MeasureTheory Set Filter
open scoped Topology

abbrev Density (d : ℕ) := ℝ × Point d → ℝ

variable {d : ℕ}

def jet (h : Scalar d) (x : Point d) := (h x, grad h x)

def energy (Ω : Region d) (ψ : Density d) (h : Scalar d) :=
  ∫ x in Ω.domain, ψ (jet h x)

def localPart (ψ : Density d) (h : Scalar d) (x : Point d) :=
  fderiv ℝ ψ (jet h x) (1, 0)

def gradientPart (ψ : Density d) (h : Scalar d) (x : Point d) : Point d :=
  fun i => fderiv ℝ ψ (jet h x) (0, Pi.single i 1)

def tension (ψ : Density d) (h : Scalar d) (x : Point d) :=
  localPart ψ h x - divergence (gradientPart ψ h) x

def densityRate (ψ : Density d) (h v : Scalar d) (x : Point d) :=
  fderiv ℝ ψ (jet h x) (jet v x)

theorem split_rate (ψ : Density d) (h v : Scalar d) (x : Point d) :
    densityRate ψ h v x = localPart ψ h x * v x + grad v x ⬝ᵥ gradientPart ψ h x := by
  have split : jet v x = v x • ((1, 0) : ℝ × Point d) +
      ∑ i, grad v x i • ((0, Pi.single i 1) : ℝ × Point d) := by
    apply Prod.ext
    · simp [jet, Prod.fst_sum]
    · ext i
      simp [jet, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  unfold densityRate
  rw [split, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, localPart, gradientPart, dotProduct, mul_comm (v x)]

/-- Local domination and measurability for differentiation under the integral.
The spatial and temporal derivatives are required to commute separately below. -/
structure Control (Ω : Region d) (ψ : Density d) (h v : ℝ → Scalar d)
    (t : ℝ) (U : Set ℝ) (B : Scalar d) : Prop where
  near : U ∈ 𝓝 t
  smooth : ∀ᵐ x ∂volume.restrict Ω.domain, ∀ s ∈ U, DifferentiableAt ℝ ψ (jet (h s) x)
  measurable : ∀ᶠ s in 𝓝 t,
    AEStronglyMeasurable (fun x => ψ (jet (h s) x)) (volume.restrict Ω.domain)
  finite : IntegrableOn (fun x => ψ (jet (h t) x)) Ω.domain
  bound : IntegrableOn B Ω.domain
  dominated : ∀ᵐ x ∂volume.restrict Ω.domain, ∀ s ∈ U, ‖densityRate ψ (h s) (v s) x‖ ≤ B x
  localInt : IntegrableOn (fun x => localPart ψ (h t) x * v t x) Ω.domain
  parts : Regular Ω (v t) (gradientPart ψ (h t))

variable {Ω : Region d} {ψ : Density d} {h v : ℝ → Scalar d}
  {t : ℝ} {U : Set ℝ} {B : Scalar d}

/-- Before imposing any boundary condition the variation has its own surface term. -/
theorem energy_rate (c : Control Ω ψ h v t U B)
    (motion : ∀ᵐ x ∂volume.restrict Ω.domain, ∀ s ∈ U,
      HasDerivAt (fun r => jet (h r) x) (jet (v s) x) s) :
    HasDerivAt (fun r => energy Ω ψ (h r))
      ((∫ x in Ω.domain, tension ψ (h t) x * v t x) +
        Ω.boundary (v t • gradientPart ψ (h t))) t := by
  let F (s : ℝ) (x : Point d) := ψ (jet (h s) x)
  let R (s : ℝ) := densityRate ψ (h s) (v s)
  have diff : ∀ᵐ x ∂volume.restrict Ω.domain, ∀ s ∈ U, HasDerivAt (F · x) (R s x) s := by
    filter_upwards [motion, c.smooth] with x dx sm s hs
    exact (sm s hs).hasFDerivAt.comp_hasDerivAt s (dx s hs)
  have int : IntegrableOn (R t) Ω.domain :=
    (c.localInt.add c.parts.right).congr_fun (fun x _ => (split_rate ψ (h t) (v t) x).symm)
      Ω.measurable
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := R)
    c.near c.measurable c.finite int.aestronglyMeasurable c.dominated c.bound diff).2
  apply der.congr_deriv
  simp only [R, split_rate, tension, sub_mul, mul_comm (divergence _ _)]
  rw [integral_add c.localInt c.parts.right, integral_sub c.localInt c.parts.left,
    ← green c.parts]
  abel

def vary (u w : Scalar d) (s : ℝ) : Scalar d := fun x => u x + s * w x

theorem vary_jet {u w : Scalar d} {x : Point d} (du : DifferentiableAt ℝ u x)
    (dw : DifferentiableAt ℝ w x) (s : ℝ) :
    HasDerivAt (fun r => jet (vary u w r) x) (jet w x) s := by
  have eq : (fun r => jet (vary u w r) x) = fun r : ℝ => jet u x + r • jet w x := by
    funext r
    apply Prod.ext
    · rfl
    · funext i
      change fderiv ℝ (fun y => u y + r * w y) x (Pi.single i 1) = _
      rw [fderiv_fun_add du (dw.const_mul r), fderiv_const_mul dw r]
      rfl
  rw [eq]
  simpa using ((hasDerivAt_id' s).smul_const (jet w x)).const_add (jet u x)

/-- 42.1. The directional derivative acts by integration against the Euler–Lagrange
density whenever the boundary term for this variation vanishes. -/
theorem first_variation {u w : Scalar d} (c : Control Ω ψ (vary u w) (fun _ => w) 0 U B)
    (du : ∀ x ∈ Ω.domain, DifferentiableAt ℝ u x)
    (bc : Ω.boundary (w • gradientPart ψ u) = 0) :
    HasDerivAt (fun s => energy Ω ψ (vary u w s))
      (∫ x in Ω.domain, tension ψ u x * w x) 0 := by
  have zero : vary u w 0 = u := by ext x; simp [vary]
  have motion : ∀ᵐ x ∂volume.restrict Ω.domain, ∀ s ∈ U,
      HasDerivAt (fun r => jet (vary u w r) x) (jet w x) s := by
    filter_upwards [ae_restrict_mem Ω.measurable] with x hx s _
    exact vary_jet (du x hx) (c.parts.scalar x hx) s
  simpa only [zero, bc, add_zero] using energy_rate c motion

end TST.Distributed
