module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Data.Matrix.Mul

@[expose] public section
noncomputable section
namespace TST.Distributed
open MeasureTheory Set

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Scalar (d : ℕ) := Point d → ℝ
abbrev Field (d : ℕ) := Point d → Point d

variable {d : ℕ}

def grad (u : Scalar d) (x : Point d) : Point d :=
  fun i => fderiv ℝ u x (Pi.single i 1)

def divergence (F : Field d) (x : Point d) :=
  ∑ i, fderiv ℝ F x (Pi.single i 1) i

/-- The geometric input on a general region is Gauss' theorem for smooth fields.
The boundary functional is evaluated on the outward flux, including its sign. -/
structure Region (d : ℕ) where
  domain : Set (Point d)
  measurable : MeasurableSet domain
  boundary : Field d → ℝ
  gauss : ∀ F, (∀ x ∈ domain, DifferentiableAt ℝ F x) →
    IntegrableOn (divergence F) domain →
    (∫ x in domain, divergence F x) = boundary F

/-- Sum of oriented face integrals, upper minus lower in each coordinate. -/
def faceFlux (a b : Point (d+1)) (F : Field (d+1)) : ℝ :=
  ∑ i : Fin (d+1),
    ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) -
      ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i)

theorem box_gauss {a b : Point (d+1)} (hle : a ≤ b) (F : Field (d+1))
    (diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hi : IntegrableOn (divergence F) (Icc a b)) :
    (∫ x in Icc a b, divergence F x) = faceFlux a b F := by
  refine integral_divergence_of_hasFDerivAt_off_countable a b hle F (fderiv ℝ F)
    ∅ countable_empty (fun x hx => (diff x hx).continuousAt.continuousWithinAt) ?_ hi
  intro x hx
  exact (diff x ⟨fun i => (hx.1 i trivial).1.le, fun i => (hx.1 i trivial).2.le⟩).hasFDerivAt

def box (a b : Point (d+1)) (hle : a ≤ b) : Region (d+1) :=
  ⟨Icc a b, measurableSet_Icc, faceFlux a b, box_gauss hle⟩

theorem product_rule {u : Scalar d} {F : Field d} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hF : DifferentiableAt ℝ F x) :
    divergence (u • F) x = u x * divergence F x + grad u x ⬝ᵥ F x := by
  simp only [divergence, (hu.hasFDerivAt.smul hF.hasFDerivAt).fderiv,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum, grad, dotProduct]

/-- Integrability of the two terms is needed separately to split the integral. -/
structure Regular (Ω : Region d) (u : Scalar d) (F : Field d) : Prop where
  scalar : ∀ x ∈ Ω.domain, DifferentiableAt ℝ u x
  vector : ∀ x ∈ Ω.domain, DifferentiableAt ℝ F x
  left : IntegrableOn (fun x => u x * divergence F x) Ω.domain
  right : IntegrableOn (fun x => grad u x ⬝ᵥ F x) Ω.domain

theorem green {Ω : Region d} {u : Scalar d} {F : Field d} (r : Regular Ω u F) :
    (∫ x in Ω.domain, u x * divergence F x) + (∫ x in Ω.domain, grad u x ⬝ᵥ F x) =
      Ω.boundary (u • F) := by
  have eq : EqOn (divergence (u • F))
      (fun x => u x * divergence F x + grad u x ⬝ᵥ F x) Ω.domain :=
    fun x hx => product_rule (r.scalar x hx) (r.vector x hx)
  rw [← integral_add r.left r.right, ← setIntegral_congr_fun (s := Ω.domain)
    Ω.measurable eq]
  exact Ω.gauss _ (fun x hx => (r.scalar x hx).smul (r.vector x hx))
    ((r.left.add r.right).congr_fun eq.symm Ω.measurable)

end TST.Distributed
