module

public import TST.ContractSignature
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace TST

/-- A forbidden command can be represented by an observable rejection and a sink.
Labels and state observations need not have the same type. -/
structure Machine (X U O L : Type*) where
  start : X
  step : X → U → X
  obs : X → O
  label : X → U → L

namespace Machine
variable {X Y U O L : Type*}

inductive Trace (O L : Type*) where
  | stop (out : O)
  | more (out : O) (label : L) (rest : Trace O L)

variable (M : Machine X U O L)

def run (x : X) : List U → X
  | [] => x
  | u :: us => run (M.step x u) us

def trace (x : X) : List U → Trace O L
  | [] => .stop (M.obs x)
  | u :: us => .more (M.obs x) (M.label x u) (trace (M.step x u) us)

def Accessible : Prop := ∀ x, ∃ w, M.run M.start w = x

def Same (x y : X) : Prop := ∀ w, M.trace x w = M.trace y w

/-- One step of partition refinement, starting from the state observations. -/
def level : ℕ → X → X → Prop
  | 0, x, y => M.obs x = M.obs y
  | n+1, x, y => M.obs x = M.obs y ∧
      ∀ u, M.label x u = M.label y u ∧ level n (M.step x u) (M.step y u)

instance levelDecidable [Fintype U] [DecidableEq O] [DecidableEq L] (n : ℕ) :
    DecidableRel (M.level n) := by
  induction n with
  | zero => intro x y; rw [level]; infer_instance
  | succ n ih =>
    intro x y
    rw [level]
    letI : DecidableRel (M.level n) := ih
    infer_instance

/-- Theorem 26.2. Exact invariant after n refinements, including the empty word. -/
theorem level_iff (n : ℕ) (x y : X) :
    M.level n x y ↔ ∀ w : List U, w.length ≤ n → M.trace x w = M.trace y w := by
  induction n generalizing x y with
  | zero => simp [level, trace]
  | succ n ih =>
    rw [level]
    constructor
    · rintro ⟨obs, next⟩ (_ | ⟨u, w⟩) len
      · simp [trace, obs]
      · simp only [trace, obs, (next u).1, (ih _ _).mp (next u).2 w (by simpa using len)]
    · intro h
      refine ⟨by simpa [trace] using h [] (by simp), fun u => ?_⟩
      have cons (w : List U) (len : w.length ≤ n) :=
        Trace.more.inj (h (u :: w) (by simpa using len))
      exact ⟨(cons [] (by simp)).2.1, (ih _ _).mpr fun w len => (cons w len).2.2⟩

def partition (n : ℕ) : Setoid X where
  r := M.level n
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h k => ?_⟩
    · exact (M.level_iff n x x).mpr fun _ _ => rfl
    · exact (M.level_iff n y x).mpr fun w l => ((M.level_iff n x y).mp h w l).symm
    · exact (M.level_iff n x z).mpr fun w l =>
        ((M.level_iff n x y).mp h w l).trans ((M.level_iff n y z).mp k w l)

noncomputable def blocks (n : ℕ) := Nat.card (Quotient (M.partition n))

theorem finer {n m : ℕ} (le : n ≤ m) {x y : X} (h : M.level m x y) : M.level n x y :=
  (M.level_iff n x y).mpr fun w len => (M.level_iff m x y).mp h w (len.trans le)

theorem stable_future (n : ℕ) (stable : M.level n = M.level (n+1)) (x y : X) :
    M.level n x y ↔ M.Same x y := by
  constructor
  · intro h w
    induction w generalizing x y with
    | nil => exact (M.level_iff n x y).mp h [] (by simp)
    | cons u w ih =>
      rw [stable, level] at h
      simp only [trace, h.1, (h.2 u).1, ih _ _ (h.2 u).2]
  · exact fun h => (M.level_iff n x y).mpr fun w _ => h w

theorem blocks_le [Finite X] (n : ℕ) : M.blocks n ≤ Nat.card X :=
  Nat.card_le_card_of_surjective (Quotient.mk (M.partition n)) Quotient.mk_surjective

theorem strict_growth [Finite X] (n : ℕ) (strict : M.level n ≠ M.level (n+1)) :
    M.blocks n < M.blocks (n+1) := by
  let f : Quotient (M.partition (n+1)) → Quotient (M.partition n) :=
    Quotient.lift (Quotient.mk (M.partition n))
      (fun _ _ h => Quotient.sound (M.finer (Nat.le_succ n) h))
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ x, rfl⟩
  by_contra! h
  have inj := (onto.bijective_of_nat_card_le h).1
  apply strict
  funext x y
  exact propext ⟨fun e => Quotient.exact (inj (a₁ := Quotient.mk _ x)
    (a₂ := Quotient.mk _ y) (Quotient.sound e)), M.finer (Nat.le_succ n)⟩

/-- At most |X| - |P₀| strict refinements. -/
theorem stabilizes [Finite X] : ∃ n ≤ Nat.card X - M.blocks 0,
    M.level n = M.level (n+1) ∧ ∀ x y, M.level n x y ↔ M.Same x y := by
  by_contra fail
  let b := Nat.card X - M.blocks 0
  have grows (k : ℕ) (hk : k ≤ b) : M.blocks k < M.blocks (k+1) := by
    apply M.strict_growth
    intro eq
    exact fail ⟨k, hk, eq, M.stable_future k eq⟩
  have lower (k : ℕ) (hk : k ≤ b+1) : M.blocks 0 + k ≤ M.blocks k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := grows k (by omega)
      specialize ih (by omega)
      omega
  have := lower (b+1) le_rfl
  have up := M.blocks_le (b+1)
  unfold b at *
  omega

theorem bounded_test [Finite X] (x y : X) :
    M.level (Nat.card X - M.blocks 0) x y ↔ M.Same x y := by
  obtain ⟨n, le, _, eq⟩ := M.stabilizes
  exact ⟨fun h => (eq x y).mp (M.finer le h),
    fun h => (M.level_iff _ _ _).mpr fun w _ => h w⟩

def future : Setoid X where
  r := M.Same
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h k w => (h w).trans (k w)⟩

abbrev State := Quotient M.future

theorem same_parts {x y : X} (h : M.Same x y) :
    M.obs x = M.obs y ∧
      ∀ u, M.label x u = M.label y u ∧ M.Same (M.step x u) (M.step y u) :=
  ⟨Trace.stop.inj (h []), fun u => ⟨(Trace.more.inj (h [u])).2.1,
    fun w => (Trace.more.inj (h (u :: w))).2.2⟩⟩

/-- Transitions and labels descend to the stable partition. -/
def minimize : Machine M.State U O L where
  start := Quotient.mk M.future M.start
  step q u := Quotient.lift (fun x => Quotient.mk M.future (M.step x u))
    (fun _ _ h => Quotient.sound (((M.same_parts h).2 u).2)) q
  obs := Quotient.lift M.obs (fun _ _ h => (M.same_parts h).1)
  label q u := Quotient.lift (fun x => M.label x u) (fun _ _ h => ((M.same_parts h).2 u).1) q

theorem quotient_trace (x : X) (w : List U) :
    M.minimize.trace (Quotient.mk M.future x) w = M.trace x w := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    rw [trace, trace]
    exact congrArg (Trace.more (M.obs x) (M.label x u)) (ih (M.step x u))

theorem quotient_accessible (reach : M.Accessible) : M.minimize.Accessible := by
  have lift (x : X) (w : List U) :
      M.minimize.run (Quotient.mk M.future x) w = Quotient.mk M.future (M.run x w) := by
    induction w generalizing x with
    | nil => rfl
    | cons u w ih => exact ih (M.step x u)
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨w, rfl⟩ := reach x
  exact ⟨w, lift _ _⟩

def Separated : Prop := ∀ x y, M.Same x y → x = y

theorem quotient_separated : M.minimize.Separated := by
  intro p q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
  intro h
  exact Quotient.sound (show M.Same x y from fun w =>
    (M.quotient_trace x w).symm.trans ((h w).trans (M.quotient_trace y w)))

/-- The stable class is a complete internal signature in the sense of §25.4. -/
theorem complete_signature : Contract.Complete M.trace (Quotient.mk M.future) := by
  intro x y
  change Quotient.mk M.future x = Quotient.mk M.future y ↔ M.trace x = M.trace y
  exact Quotient.eq.trans ⟨fun h => funext h, fun h w => congrFun h w⟩

/-- The finite test uses only comparisons at bounded depth. -/
theorem quotient_test [Finite X] (x y : X) :
    Quotient.mk M.future x = Quotient.mk M.future y ↔
      M.level (Nat.card X - M.blocks 0) x y :=
  (Quotient.eq).trans (M.bounded_test x y).symm

/-- An executable decision procedure can use |X| as a uniform upper bound
without computing the cardinal of the initial quotient. -/
instance sameDecidable [Fintype X] [Fintype U] [DecidableEq O] [DecidableEq L] :
    DecidableRel M.Same := by
  intro x y
  apply decidable_of_iff (M.level (Fintype.card X) x y)
  constructor
  · intro h
    apply (M.bounded_test x y).mp
    exact M.finer (by rw [Nat.card_eq_fintype_card]; exact Nat.sub_le _ _) h
  · exact fun h => (M.level_iff _ _ _).mpr fun w _ => h w

variable (N : Machine Y U O L)

def Equivalent : Prop := ∀ w, M.trace M.start w = N.trace N.start w

theorem quotient_equivalent : M.Equivalent M.minimize := fun w => (M.quotient_trace M.start w).symm

/-- A word leading to a state determines its entire future behavior. -/
theorem after_word {x : X} {y : Y} (h : ∀ w, M.trace x w = N.trace y w)
    (history : List U) : ∀ w, M.trace (M.run x history) w = N.trace (N.run y history) w := by
  induction history generalizing x y with
  | nil => exact h
  | cons u us ih =>
    exact ih (x := M.step x u) (y := N.step y u) fun w => (Trace.more.inj (h (u :: w))).2.2

/-- A pointed morphism preserves both kinds of outputs. -/
structure Preserves (f : X → Y) : Prop where
  start : f M.start = N.start
  obs : ∀ x, M.obs x = N.obs (f x)
  label : ∀ x u, M.label x u = N.label (f x) u
  step : ∀ x u, f (M.step x u) = N.step (f x) u

def Isomorphic : Prop := ∃ e : X ≃ Y, M.Preserves N e

theorem iso_equivalent (h : M.Isomorphic N) : M.Equivalent N := by
  obtain ⟨e, he⟩ := h
  have eq (x : X) (w : List U) : M.trace x w = N.trace (e x) w := by
    induction w generalizing x with
    | nil => simp only [trace, he.obs]
    | cons u w ih => simp only [trace, he.obs, he.label, ih, he.step]
  intro w
  rw [← he.start]
  exact eq _ _

/-- Every accessible realization maps onto any accessible, separated
realization of the same behavior. The choice of reaching history is immaterial. -/
theorem onto_separated (left : M.Accessible) (right : N.Accessible) (sep : N.Separated)
    (eq : M.Equivalent N) :
    ∃ f : X → Y, Function.Surjective f ∧ M.Preserves N f ∧
      ∀ x w, M.trace x w = N.trace (f x) w := by
  choose history reaches using left
  let f (x : X) := N.run N.start (history x)
  have same (x : X) (w : List U) : M.trace x w = N.trace (f x) w := by
    have e := M.after_word N eq (history x) w
    rw [reaches] at e
    exact e
  have maps (w : List U) : f (M.run M.start w) = N.run N.start w :=
    sep _ _ fun v => (same _ v).symm.trans (M.after_word N eq w v)
  refine ⟨f, ?_, ⟨maps [], fun x => Trace.stop.inj (same x []),
    fun x u => (Trace.more.inj (same x [u])).2.1, ?_⟩, same⟩
  · intro y
    obtain ⟨w, rfl⟩ := right y
    exact ⟨_, maps w⟩
  · intro x u
    exact sep _ _ fun w => (same _ w).symm.trans (Trace.more.inj (same x (u :: w))).2.2

theorem separated_iso (left : M.Accessible) (right : N.Accessible)
    (s : M.Separated) (t : N.Separated) (eq : M.Equivalent N) : M.Isomorphic N := by
  obtain ⟨f, onto, hom, h⟩ := M.onto_separated N left right t eq
  have inj : Function.Injective f := by
    intro x y e
    apply s
    intro w
    rw [h, h y, e]
  exact ⟨Equiv.ofBijective f ⟨inj, onto⟩, hom⟩

/-- Theorem 26.2. The quotient realizes the behavior, is accessible, and
any other accessible realization is at least as large. Equality forces
a pointed isomorphism preserving observations, labels and transitions. -/
theorem minimal_unique [Finite X] [Finite Y] (left : M.Accessible) (right : N.Accessible)
    (eq : M.Equivalent N) :
    M.minimize.Accessible ∧ M.Equivalent M.minimize ∧ Nat.card M.State ≤ Nat.card Y ∧
    (Nat.card Y = Nat.card M.State ↔ N.Isomorphic M.minimize) := by
  have reach := M.quotient_accessible left
  have same : N.Equivalent M.minimize := fun w => (eq w).symm.trans (M.quotient_equivalent w)
  obtain ⟨f, onto, hom, _⟩ := N.onto_separated M.minimize right reach M.quotient_separated same
  refine ⟨reach, M.quotient_equivalent, Nat.card_le_card_of_surjective f onto, ?_⟩
  constructor
  · intro card
    exact ⟨Equiv.ofBijective f (onto.bijective_of_nat_card_le card.le), hom⟩
  · rintro ⟨e, _⟩
    exact Nat.card_congr e

theorem equivalent_iff_minimal_iso (left : M.Accessible) (right : N.Accessible) :
    M.Equivalent N ↔ M.minimize.Isomorphic N.minimize := by
  constructor
  · intro eq
    apply separated_iso _ _ (M.quotient_accessible left) (N.quotient_accessible right)
      M.quotient_separated N.quotient_separated
    exact fun w => (M.quotient_equivalent w).symm.trans ((eq w).trans (N.quotient_equivalent w))
  · intro iso w
    exact (M.quotient_equivalent w).trans
      ((iso_equivalent _ _ iso w).trans (N.quotient_equivalent w).symm)

/-- A four-state chain with a delayed change in its transition labels.
States 2 and 3 merge, while 0 and 1 require a two-command test. -/
def chain : Machine (Fin 4) Unit Unit Bool where
  start := 0
  step x _ := if x = 3 then 3 else x + 1
  obs _ := ()
  label x _ := decide (2 ≤ x)

theorem chain_test : chain.level 1 0 1 ∧ ¬ chain.level 2 0 1 ∧
    ¬ chain.Same 0 1 ∧ chain.Same 2 3 := by decide

theorem chain_accessible : chain.Accessible := by
  have reaches : ∀ x : Fin 4, chain.run chain.start (List.replicate x.val ()) = x := by decide
  exact fun x => ⟨_, reaches x⟩

theorem chain_minimum : Nat.card chain.State = 3 := by
  let code (x : Fin 4) : Fin 3 := if x = 0 then 0 else if x = 1 then 1 else 2
  have eq : ∀ x y, chain.Same x y ↔ code x = code y := by unfold code; decide
  let f : chain.State → Fin 3 := Quotient.lift code (fun x y h => (eq x y).mp h)
  have bij : Function.Bijective f := by
    constructor
    · intro p q
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      exact fun h => Quotient.sound ((eq x y).mpr h)
    · have cover : ∀ y, ∃ x, code x = y := by unfold code; decide
      intro y
      obtain ⟨x, rfl⟩ := cover y
      exact ⟨Quotient.mk _ x, rfl⟩
  exact Nat.card_eq_of_equiv_fin (Equiv.ofBijective f bij)

end Machine
end TST
