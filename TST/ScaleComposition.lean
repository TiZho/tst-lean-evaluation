module

public import TST.ScaleCovariance
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

@[expose] public section
noncomputable section
namespace TST.Interaction
open CommonProjection Scaling ContinuousLinearEquiv

/-- A partial port relation with a unique solution wherever compatible.
The value of solve outside that domain is immaterial. -/
structure Wiring (X U P : Type*) where
  compatible : X → U → P → Prop
  solve : X → U → P
  unique : ∀ x u w, compatible x u w → solve x u = w

/-- For a linear balance, compatibility is the equality of the two maps
from the original flow to the transformed stock derivative. -/
theorem balance_compatibility {X Y P Q : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (B : P →L[ℝ] X) (B' : Q →L[ℝ] Y) (D : X ≃L[ℝ] Y) (F : P ≃L[ℝ] Q) (a : ℝ) :
    B'.comp F.toContinuousLinearMap = a • D.toContinuousLinearMap.comp B ↔
      ∀ φ, B' (F φ) = a • D (B φ) := by
  constructor
  · intro eq φ
    exact DFunLike.congr_fun eq φ
  · exact fun h => ContinuousLinearMap.ext h

variable {ι U V E : Type*} {X Y P Q O W : ι → Type*}

def bundle {M N : ι → Type*} (f : ∀ i, M i → N i) (x : ∀ i, M i) : ∀ i, N i :=
  fun i => f i (x i)

variable [DecidableEq E]

/-- Link states are components of the product too. The selector resolves
simultaneous events. All participants in the chosen event jump together. -/
def assemble (A : ∀ i, Model (X i) (P i) (O i) E)
    (L : Wiring (∀ i, X i) U (∀ i, P i)) (pick : (ι → Option E) → Option E) :
    Model (∀ i, X i) U (∀ i, O i) E where
  valid x u := L.compatible x u (L.solve x u) ∧ ∀ i, (A i).valid (x i) (L.solve x u i)
  field x u i := (A i).field (x i) (L.solve x u i)
  observe x u i := (A i).observe (x i) (L.solve x u i)
  event x u := pick (fun i => (A i).event (x i) (L.solve x u i))
  reset x u e i := if (A i).event (x i) (L.solve x u i) = some e then
    (A i).reset (x i) (L.solve x u i) e else x i

variable [Fintype ι] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {A : ∀ i, Model (X i) (P i) (O i) E} {B : ∀ i, Model (Y i) (Q i) (W i) E}
  {L : Wiring (∀ i, X i) U (∀ i, P i)} {R : Wiring (∀ i, Y i) V (∀ i, Q i)}
  {D : ∀ i, X i ≃L[ℝ] Y i} {H : U → V} {F : ∀ i, P i → Q i} {N : ∀ i, O i → W i}
  {a : ℝ}

/-- 35.1. Derive the global field, output, guard and reset identities from
local laws, a shared clock and transport of the interconnection relation. -/
theorem compose_scale (ha : 0 < a) (pick : (ι → Option E) → Option E)
    (parts : ∀ i, HybridScale (A i) (B i) (D i) (F i) (N i) a)
    (link : ∀ x u w, L.compatible x u w ↔
      R.compatible (piCongrRight D x) (H u) (bundle F w)) :
    HybridScale (assemble A L pick) (assemble B R pick) (piCongrRight D) H (bundle N) a := by
  have ports (x u) (ok : (assemble A L pick).valid x u) :
      R.solve (piCongrRight D x) (H u) = bundle F (L.solve x u) :=
    R.unique _ _ _ ((link x u _).mp ok.1)
  constructor
  · exact ha
  · intro x u ok
    simp only [assemble, ports x u ok, piCongrRight_apply, bundle]
    exact ⟨(link _ _ _).mp ok.1, fun i => (parts i).valid _ _ (ok.2 i)⟩
  · intro x u ok
    funext i
    simp only [assemble, ports x u ok, piCongrRight_apply, Pi.smul_apply, bundle]
    exact (parts i).field _ _ (ok.2 i)
  · intro x u ok
    funext i
    simp only [assemble, ports x u ok, piCongrRight_apply, bundle]
    exact (parts i).output _ _ (ok.2 i)
  · intro x u ok
    simp only [assemble, ports x u ok, piCongrRight_apply, bundle]
    exact congrArg pick (funext fun i => (parts i).guard _ _ (ok.2 i))
  · intro x u e ok _
    funext i
    simp only [assemble, ports x u ok, piCongrRight_apply, bundle]
    rw [(parts i).guard _ _ (ok.2 i)]
    split
    next hit => exact (parts i).reset _ _ _ (ok.2 i) hit
    next => rfl

theorem composed_response (ha : 0 < a) (pick : (ι → Option E) → Option E)
    (parts : ∀ i, HybridScale (A i) (B i) (D i) (F i) (N i) a)
    (link : ∀ x u w, L.compatible x u w ↔
      R.compatible (piCongrRight D x) (H u) (bundle F w))
    {u : ℝ → U} {l T : ℝ} {x : ℝ → ∀ i, X i} {y : ℝ → ∀ i, Y i}
    (uniq : Unique (assemble B R pick) (transform H a u))
    (src : Segment (assemble A L pick) u l T x)
    (dst : Segment (assemble B R pick) (transform H a u) (l / a) (T / a) y)
    (init : y (l / a) = piCongrRight D (x l)) :
    Set.EqOn y (transform (piCongrRight D) a x) (Set.Icc (l / a) (T / a)) ∧
    ∀ t ∈ Set.Icc (l / a) (T / a),
      (assemble B R pick).observe (y t) (transform H a u t) =
        bundle N ((assemble A L pick).observe (x (a * t)) (u (a * t))) := by
  have h := compose_scale ha pick parts link
  have eq := solution_eq ha h.valid h.field uniq src dst init
  refine ⟨eq, fun t ht => ?_⟩
  rw [eq ht]
  exact h.output _ _ (src.valid _ ((mem_interval ha).mp ht))

theorem composed_trace (ha : 0 < a) (pick : (ι → Option E) → Option E)
    (parts : ∀ i, HybridScale (A i) (B i) (D i) (F i) (N i) a)
    (link : ∀ x u w, L.compatible x u w ↔
      R.compatible (piCongrRight D x) (H u) (bundle F w))
    {u : ℝ → U} {l T : ℝ} {z : ∀ i, X i} {trace target}
    (uniq : Unique (assemble B R pick) (transform H a u))
    (src : Execution (assemble A L pick) u T l z trace)
    (dst : Execution (assemble B R pick) (transform H a u) (T / a) (l / a)
      (piCongrRight D z) target) :
    target = trace.map (scaleArc ha (bundle N)) :=
  hybrid_trace (compose_scale ha pick parts link) uniq src dst

end TST.Interaction
