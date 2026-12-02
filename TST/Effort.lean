module

public import TST.ContractionError
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
namespace TST.Effort
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 37.6. Les deux termes de la Hessienne sont donnés en forme bilinéaire. -/
theorem chain (φ : E → F) (h : F → ℝ) (x : E)
    (A : E → E →L[ℝ] F) (B : F → F →L[ℝ] ℝ)
    (C : E →L[ℝ] (E →L[ℝ] F)) (D : F →L[ℝ] (F →L[ℝ] ℝ))
    (a : ∀ᶠ y in 𝓝 x, HasFDerivAt φ (A y) y)
    (b : ∀ᶠ y in 𝓝 (φ x), HasFDerivAt h (B y) y)
    (c : HasFDerivAt A C x) (d : HasFDerivAt B D (φ x)) :
    HasFDerivAt (h ∘ φ) ((B (φ x)).comp (A x)) x ∧
      ∀ v w, fderiv ℝ (fderiv ℝ (h ∘ φ)) x v w =
        D (A x v) (A x w) + B (φ x) (C v w) := by
  have ax := a.self_of_nhds
  refine ⟨b.self_of_nhds.comp x ax, fun v w => ?_⟩
  have eq : fderiv ℝ (h ∘ φ) =ᶠ[𝓝 x] fun y => (B (φ y)).comp (A y) := by
    filter_upwards [a, ax.continuousAt.eventually b] with y ay by'
    exact (by'.comp y ay).fderiv
  have dd := ((d.comp x ax).clm_comp c).congr_of_eventuallyEq eq
  rw [dd.fderiv, add_comm]
  rfl

variable (ω : E → E →L[ℝ] ℝ) (D : Set E)

/-- 7.7. Exactitude implique fermeture locale. -/
theorem closed_form (H : E → ℝ) (x : E) (dh : ∀ᶠ y in 𝓝 x, HasFDerivAt H (ω y) y)
    (diff : DifferentiableAt ℝ ω x) (v w : E) :
    fderiv ℝ ω x v w = fderiv ℝ ω x w v :=
  second_derivative_symmetric_of_eventually dh diff.hasFDerivAt v w

noncomputable def work (a b : E) := ∫ᶜ x in .segment a b, ω x

/-- Un tube convexe autour du segment suffit, même si D n'est pas convexe. -/
theorem radial (op : IsOpen D) (diff : ∀ x ∈ D, DifferentiableAt ℝ ω x)
    (sym : ∀ x ∈ D, ∀ v w, fderiv ℝ ω x v w = fderiv ℝ ω x w v)
    (a b : E) (seg : segment ℝ a b ⊆ D) : HasFDerivAt (work ω a) (ω b) b := by
  have compact : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r,hr,sub⟩ := compact.exists_thickening_subset_open op seg
  have incl := self_subset_thickening hr (segment ℝ a b)
  have hb := incl (right_mem_segment ℝ a b)
  exact (((convex_segment a b).thickening r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (fun x hx => (diff x (sub hx)).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx v _ w _ => sym x (sub hx) v w) (incl (left_mem_segment ℝ a b)) hb).hasFDerivAt
      (isOpen_thickening.mem_nhds hb)

/-- Intégrale orientée le long d'un chemin polygonal dans D. -/
inductive Walk : E → E → ℝ → Prop
  | stay (x) : Walk x x 0
  | edge (x y) : segment ℝ x y ⊆ D → Walk x y (work ω x y)
  | reverse {x y c} : Walk x y c → Walk y x (-c)
  | join {x y z c d} : Walk x y c → Walk y z d → Walk x z (c+d)

theorem polygonal (op : IsOpen D) (conn : IsPreconnected D) (a : E) (ha : a ∈ D) :
    ∀ x ∈ D, ∃ c, Walk ω D a x c := by
  let P := fun x => ∃ c, Walk ω D a x c
  have localOpen (b : Prop) : IsOpen {x | x ∈ D ∧ (P x ↔ b)} := by
    apply Metric.isOpen_iff.mpr
    rintro x ⟨hx,hb⟩
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op x hx
    refine ⟨r,hr,fun y hy => ⟨sub hy, ?_⟩⟩
    have edge : Walk ω D x y (work ω x y) := .edge x y
      (((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans sub)
    rw [← hb]
    constructor
    · rintro ⟨c,h⟩; exact ⟨_,h.join edge.reverse⟩
    · rintro ⟨c,h⟩; exact ⟨_,h.join edge⟩
  intro x hx
  by_contra h
  have pa : P a := ⟨0,.stay a⟩
  obtain ⟨y,_,⟨_,yes⟩,⟨_,no⟩⟩ := conn _ _ (localOpen True) (localOpen False)
    (fun y hy => by by_cases p : P y <;> simp [hy,p])
    ⟨a,ha,ha,iff_true_intro pa⟩ ⟨x,hx,hx,iff_false_intro h⟩
  exact no.mp (yes.mpr trivial)

theorem potential (op : IsOpen D) (diff : ∀ x ∈ D, DifferentiableAt ℝ ω x)
    (sym : ∀ x ∈ D, ∀ v w, fderiv ℝ ω x v w = fderiv ℝ ω x w v)
    (a : E) (connected : ∀ x ∈ D, ∃ c, Walk ω D a x c)
    (periods : ∀ c, Walk ω D a a c → c = 0) :
    ∃ H : E → ℝ, ∀ x ∈ D, HasFDerivAt H (ω x) x := by
  classical
  let H := fun x => if hx : x ∈ D then (connected x hx).choose else 0
  have path (x) (hx : x ∈ D) : Walk ω D a x (H x) := by
    simp only [H, dite_eq_left hx]
    exact (connected x hx).choose_spec
  refine ⟨H, fun x hx => ?_⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op x hx
  have seg (y) (hy : y ∈ ball x r) : segment ℝ x y ⊆ D :=
    ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans sub
  apply ((radial ω D op diff sym x x (seg x (mem_ball_self hr))).const_add (H x)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hr] with y hy
  have h := periods _ (((path x hx).join (.edge x y (seg y hy))).join (path y (sub hy)).reverse)
  linarith

end TST.Effort
