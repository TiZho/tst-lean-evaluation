module

public import TST.StockAccounting

@[expose] public section
namespace TST.Projection

open Set Filter
open scoped Topology
variable {X Z U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- 6.5. Une famille indexée par P décrit les trajectoires admissibles.
Chaque paire admissible est réalisable au départ sur un intervalle non trivial. -/
theorem exact_iff {P : Type*} (valid : X → U → Prop) (T : P → ℝ)
    (x : P → ℝ → X) (u : P → ℝ → U) (z : P → ℝ → Z)
    (π : X → Z) (D : X → X →L[ℝ] Z) (F : X → U → X) (G : Z → U → Z)
    (proj : ∀ a, HasFDerivAt π (D a) a)
    (cover : ∀ a v, valid a v → ∃ p, 0 < T p ∧ x p 0 = a ∧ u p 0 = v)
    (admissible : ∀ p t, t ∈ Icc 0 (T p) → valid (x p t) (u p t))
    (full : ∀ p t, t ∈ Icc 0 (T p) → HasDerivAt (x p) (F (x p t) (u p t)) t)
    (initial : ∀ p, z p 0 = π (x p 0))
    (reduced : ∀ p t, t ∈ Icc 0 (T p) → HasDerivAt (z p) (G (z p t) (u p t)) t)
    (unique : ∀ p y, y 0 = z p 0 →
      (∀ t ∈ Icc 0 (T p), HasDerivAt y (G (y t) (u p t)) t) → EqOn y (z p) (Icc 0 (T p))) :
    (∀ p, EqOn (π ∘ x p) (z p) (Icc 0 (T p))) ↔
      ∀ a v, valid a v → D a (F a v) = G (π a) v := by
  constructor
  · intro same a v hv
    obtain ⟨p, hp, rfl, rfl⟩ := cover a v hv
    have zero : (0 : ℝ) ∈ Icc 0 (T p) := ⟨le_rfl, hp.le⟩
    have d := (proj _).comp_hasDerivAt 0 (full p 0 zero)
    have e := (reduced p 0 zero).hasDerivWithinAt.congr (same p) (same p zero)
    rw [initial p] at e
    exact (d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hp 0 zero)).symm.trans
      (e.derivWithin (uniqueDiffOn_Icc hp 0 zero))
  · intro eq p
    apply unique p (π ∘ x p) (initial p).symm
    intro t ht
    simpa only [Function.comp_apply, eq _ _ (admissible p t ht)] using
      (proj _).comp_hasDerivAt t (full p t ht)

/-- 6.6. L'identification des coefficients n'exige pas la surjectivité de Q. -/
theorem linear_iff [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Q : X →L[ℝ] Z) (A : X →L[ℝ] X) (B : U →L[ℝ] X)
    (R : Z →L[ℝ] Z) (S : U →L[ℝ] Z) :
    (∀ x u, Q (A x + B u) = R (Q x) + S u) ↔ Q.comp A = R.comp Q ∧ S = Q.comp B := by
  constructor
  · intro h
    constructor
    · ext x
      simpa using h x 0
    · ext u
      simpa using (h 0 u).symm
  · rintro ⟨h, rfl⟩ x u
    rw [map_add, ← ContinuousLinearMap.comp_apply Q A, h]
    rfl

/-- Sorties, gardes et sauts projetés descendent exactement s'ils sont constants sur les fibres. -/
theorem factors {A B C : Type*} (π : A → B) (onto : Function.Surjective π) (f : A → C) :
    (∃ g : B → C, f = g ∘ π) ↔ ∀ a b, π a = π b → f a = f b := by
  constructor
  · rintro ⟨g, rfl⟩ a b h
    exact congrArg g h
  · intro h
    choose lift hl using onto
    exact ⟨f ∘ lift, funext fun a => h _ _ (hl _).symm⟩

end TST.Projection
