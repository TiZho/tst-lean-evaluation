module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Contract
open scoped ENNReal

variable {S A B U J T : Type*}

/-- Definition 25.1. U indexes admissible excitations and T the declared times.
The run includes the initialization convention. Each channel has its own output type. -/
def signature {X : S → Type*} {Y : J → Type*} (run : (s : S) → U → T → X s)
    (observe : (s : S) → (j : J) → X s → Y j) (s : S) (u : U) (j : J) (t : T) : Y j :=
  observe s j (run s u t)

/-- The comparison applies to any fixed observation contract. -/
def Exact (Φ : S → A) (s t : S) : Prop := Φ s = Φ t

theorem signature_iff {X : S → Type*} {Y : J → Type*} (run : (s : S) → U → T → X s)
    (observe : (s : S) → (j : J) → X s → Y j) {s t : S} :
    Exact (signature run observe) s t ↔
      ∀ u j time, observe s j (run s u time) = observe t j (run t u time) := by
  constructor
  · intro h u j time
    exact congrFun (congrFun (congrFun h u) j) time
  · intro h
    exact funext fun u => funext fun j => funext (h u j)

/-- Proposition 25.2. -/
theorem exact_equivalence (Φ : S → A) : Equivalence (Exact Φ) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

theorem refinement {fine : S → A} {coarse : S → B} (P : A → B)
    (factor : coarse = P ∘ fine) : ∀ ⦃s t⦄, Exact fine s t → Exact coarse s t := by
  subst coarse
  exact fun _ _ h => congrArg P h

/-- Restricting excitations, channels and horizon can be done simultaneously. -/
theorem restriction {V I D : Type*} {Y : J → Type*}
    (Φ : S → U → (j : J) → T → Y j) (input : V → U) (channel : I → J) (time : D → T)
    {s t : S} (h : Exact Φ s t) :
    Exact (fun x u i d => Φ x (input u) (channel i) (time d)) s t :=
  refinement (fine := Φ) (fun f u i d => f (input u) (channel i) (time d)) rfl h

/-- Admissibility requires both systems to meet the same specification. -/
def JointlyAdmissible (F : Set S) (s t : S) : Prop := s ∈ F ∧ t ∈ F

/-- Each parent is represented by its observable response to the component. -/
def Substitutable {P : Type*} (parent : P → S → B) (s t : S) : Prop :=
  ∀ p, Exact (parent p) s t

theorem substitution_of_factorization {P : Type*} {Φ : S → A} {parent : P → S → B}
    (factor : ∀ p, ∃ f : A → B, parent p = f ∘ Φ) {s t : S} (h : Exact Φ s t) :
    Substitutable parent s t := by
  intro p
  obtain ⟨f, hf⟩ := factor p
  exact refinement f hf h

/-- Both bits are admissible. A parent reading the second bit distinguishes
systems that agree on the first bit alone. -/
theorem hidden_coordinate :
    JointlyAdmissible Set.univ (false, false) (true, false) ∧
    ¬ Exact Prod.fst (false, false) (true, false) ∧
    Exact Prod.fst (false, false) (false, true) ∧
    ¬ Substitutable (fun _ : Unit => Prod.snd) (false, false) (false, true) := by
  simp [JointlyAdmissible, Substitutable, Exact]

section Errors

variable {X : J → Type*} (Φ : S → U → (j : J) → X j)
    (d : (j : J) → X j → X j → ℝ≥0∞)

/-- X j is the trajectory space for channel j. No cross-channel sum is used. -/
def gap (j : J) (s t : S) : ℝ≥0∞ := ⨆ u, d j (Φ s u j) (Φ t u j)

def Within (ε : J → ℝ≥0∞) (s t : S) : Prop := ∀ j, gap Φ d j s t ≤ ε j

variable (tri : ∀ j x y z, d j x z ≤ d j x y + d j y z)
include tri

/-- Proposition 25.3. Neither the supremum nor the budgets need be finite. -/
theorem gap_triangle (j : J) (s t v : S) :
    gap Φ d j s v ≤ gap Φ d j s t + gap Φ d j t v := by
  apply iSup_le
  intro u
  exact (tri j _ (Φ t u j) _).trans (add_le_add
    (le_iSup (fun w => d j (Φ s w j) (Φ t w j)) u)
    (le_iSup (fun w => d j (Φ t w j) (Φ v w j)) u))

theorem compose_budgets {ε η : J → ℝ≥0∞} {s t v : S}
    (h : Within Φ d ε s t) (k : Within Φ d η t v) :
    Within Φ d (ε + η) s v :=
  fun j => (gap_triangle Φ d tri j s t v).trans (add_le_add (h j) (k j))

theorem reference_diameter (symm : ∀ j x y, d j x y = d j y x)
    {ε : J → ℝ≥0∞} {s t ref : S} (h : Within Φ d ε s ref) (k : Within Φ d ε t ref) :
    Within Φ d (ε + ε) s t := by
  apply compose_budgets Φ d tri h
  intro j
  have eq : gap Φ d j ref t = gap Φ d j t ref :=
    iSup_congr fun u => symm j (Φ ref u j) (Φ t u j)
  exact eq.le.trans (k j)

end Errors

/-- Zero tolerance recovers exact equality when each trajectory distance
separates points. This need not hold for a pseudodistance. -/
theorem zero_budget_iff {X : J → Type*} (Φ : S → U → (j : J) → X j)
    (d : (j : J) → X j → X j → ℝ≥0∞) (sep : ∀ j x y, d j x y = 0 ↔ x = y)
    {s t : S} : Within Φ d 0 s t ↔ Exact Φ s t := by
  constructor
  · intro h
    refine funext fun u => funext fun j => (sep _ _ _).mp ?_
    exact nonpos_iff_eq_zero.mp
      ((le_iSup (fun w => d j (Φ s w j) (Φ t w j)) u).trans (h j))
  · intro h j
    apply iSup_le
    intro u
    exact ((sep _ _ _).mpr (congrFun (congrFun h u) j)).le

/-- Constant scalar trajectories with a single input and channel. -/
def constantGap (x y : ℝ) :=
  gap (fun (s : ℝ) (_ : Unit) (_ : Unit) => s) (fun _ => edist) () x y

theorem constant_gap (x y : ℝ) : constantGap x y = ENNReal.ofReal |x-y| := by
  simp [constantGap, gap, edist_dist, Real.dist_eq]

theorem fixed_threshold_fails {ε : ℝ} (pos : 0 < ε) :
    constantGap 0 ε = ENNReal.ofReal ε ∧ constantGap ε (2*ε) = ENNReal.ofReal ε ∧
    constantGap 0 (2*ε) = ENNReal.ofReal (2*ε) ∧
    ¬ constantGap 0 (2*ε) ≤ ENNReal.ofReal ε := by
  rw [constant_gap, constant_gap, constant_gap, zero_sub, zero_sub, abs_neg, abs_neg,
    show ε - 2*ε = -ε by ring, abs_neg, abs_of_pos pos, abs_of_pos (by linarith : 0 < 2*ε)]
  exact ⟨rfl, rfl, rfl, not_le.mpr (ENNReal.ofReal_lt_ofReal_iff_of_nonneg pos.le |>.mpr
    (by linarith))⟩

section Design

/-- §25.4. The parameter spaces need not coincide. -/
def matching {P Q : Type*} (Φ : S → A) (a : P → S) (b : Q → S) : Set (P × Q) :=
  {p | Exact Φ (a p.1) (b p.2)}

def Sufficient (Φ : S → A) (σ : S → B) : Prop :=
  ∀ ⦃s t⦄, Exact σ s t → Exact Φ s t

def Complete (Φ : S → A) (σ : S → B) : Prop :=
  ∀ s t, Exact σ s t ↔ Exact Φ s t

theorem Complete.sufficient {Φ : S → A} {σ : S → B} (h : Complete Φ σ) :
    Sufficient Φ σ := fun _ _ e => (h _ _).mp e

theorem matching_of_sufficient {P Q : Type*} {Φ : S → A} {σ : S → B}
    (h : Sufficient Φ σ) (a : P → S) (b : Q → S) : matching σ a b ⊆ matching Φ a b :=
  fun _ e => h e

theorem matching_of_complete {P Q : Type*} {Φ : S → A} {σ : S → B}
    (h : Complete Φ σ) (a : P → S) (b : Q → S) : matching Φ a b = matching σ a b := by
  ext p
  exact (h _ _).symm

/-- A criterion fixed by the observation is constant within an exact class. -/
theorem criterion_fixed {Φ : S → A} (criterion : A → ℝ) {s t : S} (h : Exact Φ s t) :
    criterion (Φ s) = criterion (Φ t) := congrArg criterion h

variable [TopologicalSpace S] {F : Set S}

theorem minimum_attained (compact : IsCompact F) (ne : F.Nonempty)
    {cost : S → ℝ} (cont : ContinuousOn cost F) : ∃ s ∈ F, IsMinOn cost F s :=
  compact.exists_isMinOn ne cont

/-- A strictly monotone scalar cost on the vector of criteria rules out
a feasible improvement in one criterion without worsening another. -/
theorem pareto_choice (compact : IsCompact F) (ne : F.Nonempty)
    (criteria : S → J → ℝ) (cost : (J → ℝ) → ℝ) (strict : StrictMono cost)
    (cont : ContinuousOn (cost ∘ criteria) F) :
    ∃ s ∈ F, IsMinOn (cost ∘ criteria) F s ∧ ∀ t ∈ F, ¬ criteria t < criteria s := by
  obtain ⟨s, hs, best⟩ := minimum_attained compact ne cont
  exact ⟨s, hs, best, fun t ht h => (strict h).not_ge (isMinOn_iff.mp best t ht)⟩

end Design
end TST.Contract
