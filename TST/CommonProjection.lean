module

public import TST.Projection

@[expose] public section
namespace TST.CommonProjection
open Set

variable {X Y Z U O E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The selected event includes the declared priority rule for simultaneous guards. -/
structure Model (X U O E : Type*) where
  valid : X → U → Prop
  field : X → U → X
  observe : X → U → O
  event : X → U → Option E
  reset : X → U → E → X

/-- Only valid states and inputs need satisfy the projection identities. -/
structure Projects (A : Model X U O E) (R : Model Z U O E) (π : X → Z) : Prop where
  valid : ∀ x v, A.valid x v → R.valid (π x) v
  flow : ∀ x v, A.valid x v → ∃ D : X →L[ℝ] Z,
    HasFDerivAt π D x ∧ D (A.field x v) = R.field (π x) v
  output : ∀ x v, A.valid x v → A.observe x v = R.observe (π x) v

structure Jumps (A : Model X U O E) (R : Model Z U O E) (π : X → Z) : Prop where
  guard : ∀ x v, A.valid x v → A.event x v = R.event (π x) v
  reset : ∀ x v e, A.valid x v → A.event x v = some e →
    π (A.reset x v e) = R.reset (π x) v e

/-- A closed continuous segment, including the state just before any reset. -/
structure Segment (A : Model X U O E) (u : ℝ → U) (a b : ℝ) (x : ℝ → X) : Prop where
  ordered : a ≤ b
  valid : ∀ t ∈ Icc a b, A.valid (x t) (u t)
  motion : ∀ t ∈ Icc a b, HasDerivWithinAt x (A.field (x t) (u t)) (Icc a b) t

/-- Uniqueness for the reduced ODE, for the input being compared. -/
def Unique (R : Model Z U O E) (u : ℝ → U) : Prop :=
  ∀ ⦃a b x y⦄, Segment R u a b x → Segment R u a b y → x a = y a → EqOn x y (Icc a b)

variable {A : Model X U O E} {B : Model Y U O E} {R : Model Z U O E}
  {π : X → Z} {ρ : Y → Z} {u : ℝ → U} {a b c : ℝ} {x : ℝ → X} {y : ℝ → Y}

theorem Segment.project (s : Segment A u a b x) (p : Projects A R π) :
    Segment R u a b (π ∘ x) := by
  refine ⟨s.ordered, fun t ht => p.valid _ _ (s.valid t ht), ?_⟩
  intro t ht
  obtain ⟨D, dp, eq⟩ := p.flow _ _ (s.valid t ht)
  simpa only [Function.comp_apply, eq] using dp.comp_hasDerivWithinAt t (s.motion t ht)

theorem Segment.restrict (s : Segment A u a b x) (lo : a ≤ c) (hi : c ≤ b) :
    Segment A u a c x := by
  have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hi
  exact ⟨lo, fun t ht => s.valid t (sub ht), fun t ht => (s.motion t (sub ht)).mono sub⟩

/-- Theorem 26.1 on one continuous segment. -/
theorem common_evolution (p : Projects A R π) (q : Projects B R ρ) (uniq : Unique R u)
    (sx : Segment A u a b x) (sy : Segment B u a b y) (init : π (x a) = ρ (y a)) :
    EqOn (π ∘ x) (ρ ∘ y) (Icc a b) ∧
    ∀ t ∈ Icc a b, A.observe (x t) (u t) = B.observe (y t) (u t) := by
  have eq := uniq (sx.project p) (sy.project q) init
  refine ⟨eq, fun t ht => ?_⟩
  rw [p.output _ _ (sx.valid t ht), q.output _ _ (sy.valid t ht),
    show π (x t) = ρ (y t) from eq ht]

/-- Equality as functions of the admissible excitation and observation time. -/
theorem same_signature {I : Type*} (p : Projects A R π) (q : Projects B R ρ)
    (input : I → ℝ → U) (left : I → ℝ → X) (right : I → ℝ → Y)
    (uniq : ∀ i, Unique R (input i))
    (sx : ∀ i, Segment A (input i) a b (left i))
    (sy : ∀ i, Segment B (input i) a b (right i))
    (init : ∀ i, π (left i a) = ρ (right i a)) :
    (fun i (t : Icc a b) => A.observe (left i t) (input i t)) =
      (fun i (t : Icc a b) => B.observe (right i t) (input i t)) := by
  funext i t
  exact (common_evolution p q (uniq i) (sx i) (sy i) (init i)).2 t t.property

/-- A visible arc records both endpoints, the entire output and the event, if any. -/
structure Arc (O E : Type*) where
  start : ℝ
  stop : ℝ
  output : Icc start stop → O
  event : Option E

def arc (A : Model X U O E) (u : ℝ → U) (a b : ℝ) (x : ℝ → X) : Arc O E :=
  ⟨a, b, fun t => A.observe (x t) (u t), A.event (x b) (u b)⟩

/-- Each segment ends at the earlier of the horizon and the first enabled
event. An event at the horizon is processed before termination. -/
structure Leg (A : Model X U O E) (u : ℝ → U) (a b T : ℝ) (x : ℝ → X) : Prop
    extends Segment A u a b x where
  bound : b ≤ T
  quiet : ∀ t ∈ Ico a b, A.event (x t) (u t) = none
  stop : A.event (x b) (u b) = none → b = T

variable {T : ℝ}

theorem Leg.project (s : Leg A u a b T x) (p : Projects A R π) (j : Jumps A R π) :
    Leg R u a b T (π ∘ x) := by
  refine ⟨s.toSegment.project p, s.bound, fun t ht => ?_, fun h => ?_⟩
  · exact (j.guard _ _ (s.valid t (Ico_subset_Icc_self ht))).symm.trans (s.quiet t ht)
  · exact s.stop ((j.guard _ _ (s.valid b ⟨s.ordered, le_rfl⟩)).trans h)

theorem arc_project (s : Segment A u a b x) (p : Projects A R π) (j : Jumps A R π) :
    arc A u a b x = arc R u a b (π ∘ x) := by
  unfold arc
  congr 1
  · funext t
    exact p.output _ _ (s.valid t t.property)
  · exact j.guard _ _ (s.valid b ⟨s.ordered, le_rfl⟩)

/-- The time of the next event is derived by uniqueness on the overlap. -/
theorem stop_le {v w : ℝ → Z} (uniq : Unique R u)
    (s : Leg R u a b T v) (r : Leg R u a c T w) (init : v a = w a) : b ≤ c := by
  by_contra! h
  have eq : v c = w c := uniq (s.toSegment.restrict r.ordered h.le) r.toSegment init
    ⟨r.ordered, le_rfl⟩
  have quiet := s.quiet c ⟨r.ordered, h⟩
  rw [eq] at quiet
  exact h.not_ge (s.bound.trans_eq (r.stop quiet).symm)

/-- Finite hybrid executions with the same external input in absolute time. -/
inductive Execution (A : Model X U O E) (u : ℝ → U) (T : ℝ) :
    ℝ → X → List (Arc O E) → Prop
  | finish {a : ℝ} {x : ℝ → X} (s : Leg A u a T T x) (done : A.event (x T) (u T) = none) :
      Execution A u T a (x a) [arc A u a T x]
  | jump {a b : ℝ} {x : ℝ → X} {e : E} {tail : List (Arc O E)}
      (s : Leg A u a b T x) (hit : A.event (x b) (u b) = some e)
      (next : Execution A u T b (A.reset (x b) (u b) e) tail) :
      Execution A u T a (x a) (arc A u a b x :: tail)

theorem Execution.project (p : Projects A R π) (j : Jumps A R π)
    {x₀ : X} {trace} (run : Execution A u T a x₀ trace) :
    Execution R u T a (π x₀) trace := by
  induction run with
  | finish s done =>
    rw [arc_project s.toSegment p j]
    exact .finish (s.project p j)
      ((j.guard _ _ (s.valid _ ⟨s.ordered, le_rfl⟩)).symm.trans done)
  | jump s hit _ ih =>
    have valid := s.valid _ ⟨s.ordered, le_rfl⟩
    rw [j.reset _ _ _ valid hit] at ih
    rw [arc_project s.toSegment p j]
    exact .jump (s.project p j) ((j.guard _ _ valid).symm.trans hit) ih

private theorem same_leg {v w : ℝ → Z} (uniq : Unique R u)
    (s : Leg R u a b T v) (r : Leg R u a b T w) (init : v a = w a) :
    arc R u a b v = arc R u a b w ∧ v b = w b := by
  have eq := uniq s.toSegment r.toSegment init
  have endEq : v b = w b := eq ⟨s.ordered, le_rfl⟩
  refine ⟨?_, endEq⟩
  unfold arc
  rw [endEq]
  congr 1
  funext t
  rw [eq t.property]

theorem execution_unique (uniq : Unique R u) {z z' : Z} {l r : List (Arc O E)}
    (left : Execution R u T a z l) (right : Execution R u T a z' r)
    (init : z = z') : l = r := by
  induction left generalizing z' r with
  | @finish a v s done =>
    cases right with
    | finish t _ => exact congrArg (fun d => [d]) (same_leg uniq s t init).1
    | @jump _ b w e tail t hit _ =>
      have eq : b = T := le_antisymm t.bound (stop_le uniq s t init)
      subst b
      rw [← (same_leg uniq s t init).2, done] at hit
      contradiction
  | @jump a b v e tail s hit _ ih =>
    cases right with
    | finish t done =>
      have eq : b = T := le_antisymm s.bound (stop_le uniq t s init.symm)
      subst b
      rw [(same_leg uniq s t init).2, done] at hit
      contradiction
    | @jump _ c w f rest t fired next =>
      have eq := le_antisymm (stop_le uniq s t init) (stop_le uniq t s init.symm)
      subst c
      obtain ⟨out, last⟩ := same_leg uniq s t init
      rw [last, fired] at hit
      cases hit
      rw [out, ih next (by rw [last])]

/-- Theorem 26.1 with jumps. Both the event sequence and all observations
between events agree, without assuming matching event times. -/
theorem hybrid_signature (p : Projects A R π) (q : Projects B R ρ)
    (j : Jumps A R π) (k : Jumps B R ρ) (uniq : Unique R u)
    {x₀ : X} {y₀ : Y} {l r : List (Arc O E)}
    (left : Execution A u T a x₀ l) (right : Execution B u T a y₀ r)
    (init : π x₀ = ρ y₀) : l = r :=
  execution_unique uniq (left.project p j) (right.project q k) init

end TST.CommonProjection
