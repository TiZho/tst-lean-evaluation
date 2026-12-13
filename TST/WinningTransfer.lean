module

public import TST.Recovery

@[expose] public section
namespace TST.WinningTransfer
open Viability

variable {X Y U V : Type*}

/-- The destination command is chosen before its disturbance. Use the
universal relation for C if command labels are not part of the interface. -/
def Alternating (A : Game X U) (B : Game Y V) (R : X → Y → Prop) (C : U → V → Prop) : Prop :=
  ∀ x y, R x y → ∀ u ∈ A.moves x, ∃ v ∈ B.moves y, C u v ∧
    ∀ z ∈ B.outcomes y v, ∃ w ∈ A.outcomes x u, R w z

/-- A witness on the whole feedback tree, retaining the command correspondence. -/
def Paired (A : Game X U) (B : Game Y V) (R : X → Y → Prop) (C : U → V → Prop)
    {n x y} : Plan A n x → Plan B n y → Prop
  | .stop, .stop => R x y
  | .act u _ f, .act v _ g => R x y ∧ C u v ∧
      ∀ z (hz : z ∈ B.outcomes y v), ∃ w, ∃ hw : w ∈ A.outcomes x u,
        Paired A B R C (f w hw) (g z hz)

variable {A : Game X U} {B : Game Y V} {R : X → Y → Prop} {C : U → V → Prop}
    {x : X} {y : Y}

theorem paired_plan (forward : Alternating A B R C) (rel : R x y)
    {n} (p : Plan A n x) : ∃ q : Plan B n y, Paired A B R C p q := by
  induction p generalizing y with
  | stop => exact ⟨.stop, rel⟩
  | @act n x u legal f ih =>
    obtain ⟨v, ok, lab, matchNext⟩ := forward x y rel u legal
    have choices (z : Y) (hz : z ∈ B.outcomes y v) :
        ∃ q : Plan B n z, ∃ w, ∃ hw : w ∈ A.outcomes x u, Paired A B R C (f w hw) q := by
      obtain ⟨w, hw, h⟩ := matchNext z hz
      obtain ⟨q, pair⟩ := ih w hw h
      exact ⟨q, w, hw, pair⟩
    exact ⟨.act v ok (fun z hz => (choices z hz).choose),
      rel, lab, fun z hz => (choices z hz).choose_spec⟩

variable {S D : Finset X} {T E : Finset Y}

/-- One pair of plans transfers both exact-terminal and first-hit semantics. -/
theorem paired_wins (safe : ∀ x y, R x y → x ∈ S → y ∈ T)
    (target : ∀ x y, R x y → x ∈ D → y ∈ E)
    {n} {p : Plan A n x} {q : Plan B n y} (pair : Paired A B R C p q) :
    (Guarantees A S D p → Guarantees B T E q) ∧ (HitsBy A S D p → HitsBy B T E q) := by
  induction p generalizing y with
  | stop =>
    cases q
    exact ⟨target _ _ pair, target _ _ pair⟩
  | act u legal f ih =>
    cases q with
    | act v ok g =>
      obtain ⟨rel, _, next⟩ := pair
      constructor
      · rintro ⟨hs, wins⟩
        refine ⟨safe _ _ rel hs, fun z hz => ?_⟩
        obtain ⟨w, hw, h⟩ := next z hz
        exact (ih w hw h).1 (wins w hw)
      · rintro (hit | ⟨hs, wins⟩)
        · exact Or.inl (target _ _ rel hit)
        refine Or.inr ⟨safe _ _ rel hs, fun z hz => ?_⟩
        obtain ⟨w, hw, h⟩ := next z hz
        exact (ih w hw h).2 (wins w hw)

theorem layer_transfer [DecidableEq X] [DecidableEq Y] (forward : Alternating A B R C)
    (safe : ∀ x y, R x y → x ∈ S → y ∈ T)
    (target : ∀ x y, R x y → x ∈ D → y ∈ E)
    (rel : R x y) (n : ℕ) (win : x ∈ layer A S D n) : y ∈ layer B T E n := by
  obtain ⟨p, hp⟩ := (mem_layer_iff_plan A S D n x).mp win
  obtain ⟨q, pair⟩ := paired_plan forward rel p
  exact (mem_layer_iff_plan B T E n y).mpr ⟨q, (paired_wins safe target pair).1 hp⟩

theorem hit_transfer (forward : Alternating A B R C)
    (safe : ∀ x y, R x y → x ∈ S → y ∈ T)
    (target : ∀ x y, R x y → x ∈ D → y ∈ E)
    (rel : R x y) (n : ℕ) (win : ∃ p : Plan A n x, HitsBy A S D p) :
    ∃ q : Plan B n y, HitsBy B T E q := by
  obtain ⟨p, hp⟩ := win
  obtain ⟨q, pair⟩ := paired_plan forward rel p
  exact ⟨q, (paired_wins safe target pair).2 hp⟩

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq Y] in
theorem kernel_all (A : Game X U) (S : Finset X) (x : X) :
    x ∈ kernel A S ↔ ∀ n, x ∈ kernelAt A S n := by
  refine ⟨fun h n => ?_, fun h => h S.card⟩
  have sub (k : ℕ) : kernel A S ⊆ kernelAt A S k := by
    induction k with
    | zero =>
      intro w hw
      exact ((mem_pre A S).mp ((kernel_fixed A S).symm.subset hw)).1
    | succ k ih =>
      exact fun _ hw => pre_mono A S ih ((kernel_fixed A S).symm.subset hw)
  exact sub n h

theorem kernel_transfer (forward : Alternating A B R C)
    (safe : ∀ x y, R x y → x ∈ S → y ∈ T) (rel : R x y)
    (viable : x ∈ kernel A S) : y ∈ kernel B T :=
  (kernel_all B T y).mpr fun n =>
    layer_transfer forward safe safe rel n ((kernel_all A S x).mp viable n)

theorem same_rank (h : ∀ n, x ∈ layer A S D n ↔ y ∈ layer B T E n) :
    recoveryRank A S D x = recoveryRank B T E y := by
  cases eq : recoveryRank A S D x with
  | none =>
    have never := (rank_eq_none_iff A S D x).mp eq
    exact ((rank_eq_none_iff B T E y).mpr fun n win => never n ((h n).mpr win)).symm
  | some n =>
    obtain ⟨win, first⟩ := (rank_eq_some_iff A S D x n).mp eq
    exact ((rank_eq_some_iff B T E y n).mpr
      ⟨(h n).mp win, fun m lt w => first m lt ((h m).mpr w)⟩).symm

/-- Theorem 27.3. No equality of the two state counts or stabilization
times is assumed. The value none records an infinite recovery rank. -/
theorem winning_horizons (forward : Alternating A B R C)
    (backward : Alternating B A (flip R) (flip C))
    (safe : ∀ x y, R x y → (x ∈ S ↔ y ∈ T))
    (target : ∀ x y, R x y → (x ∈ D ↔ y ∈ E)) (rel : R x y) :
    (∀ n, x ∈ layer A S D n ↔ y ∈ layer B T E n) ∧
    (∀ n, (∃ p : Plan A n x, HitsBy A S D p) ↔ ∃ q : Plan B n y, HitsBy B T E q) ∧
    recoveryRank A S D x = recoveryRank B T E y ∧ (x ∈ kernel A S ↔ y ∈ kernel B T) := by
  have sf := fun a b r => (safe a b r).mp
  have sb := fun b a (r : flip R b a) => (safe a b r).mpr
  have tf := fun a b r => (target a b r).mp
  have tb := fun b a (r : flip R b a) => (target a b r).mpr
  have layers (n : ℕ) : x ∈ layer A S D n ↔ y ∈ layer B T E n :=
    ⟨layer_transfer forward sf tf rel n, layer_transfer backward sb tb rel n⟩
  exact ⟨layers, fun n => ⟨hit_transfer forward sf tf rel n, hit_transfer backward sb tb rel n⟩,
    same_rank layers, kernel_transfer forward sf rel, kernel_transfer backward sb rel⟩

end TST.WinningTransfer
