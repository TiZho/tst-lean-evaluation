module

public import TST.PartialInformation
public import TST.Decision
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.RobustDecision
open PartialInformation

variable {M Y A : Type*}

/-- The declared envelope includes all allowed errors. The response
alphabet may be infinite and the model envelopes may overlap. -/
structure Experiment (M Y : Type*) where
  answers : M → Set Y
  possible : ∀ m, (answers m).Nonempty

variable (B : Finset M) (e : Experiment M Y)

open Classical in
def update (y : Y) : Finset M := B.filter fun m => y ∈ e.answers m

theorem mem_update (y : Y) (m : M) :
    m ∈ update B e y ↔ m ∈ B ∧ y ∈ e.answers m := by
  classical
  exact Finset.mem_filter

theorem update_subset (y : Y) : update B e y ⊆ B :=
  fun m hm => ((mem_update B e y m).mp hm).1

section History
variable (tests : ℕ → Experiment M Y) (obs : ℕ → Y)

/-- Along the realized history, tests may have been chosen adaptively. -/
def remaining : ℕ → Finset M
  | 0 => B
  | n+1 => update (remaining n) (tests n) (obs n)

theorem mem_remaining (m : M) (n : ℕ) :
    m ∈ remaining B tests obs n ↔
      m ∈ B ∧ ∀ k < n, obs k ∈ (tests k).answers m := by
  induction n with
  | zero => simp [remaining]
  | succ n ih =>
    rw [remaining, mem_update, ih, Nat.forall_lt_succ_right, and_assoc]

theorem decreasing : Antitone (remaining B tests obs) :=
  antitone_nat_of_succ_le fun n => update_subset (remaining B tests obs n) (tests n) (obs n)

/-- An empty update means that every initial model has been contradicted
at least once. Nothing is reintroduced when this happens. -/
theorem inconsistent_iff (n : ℕ) :
    remaining B tests obs n = ∅ ↔
      ∀ m ∈ B, ∃ k < n, obs k ∉ (tests k).answers m := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_remaining, not_and, not_forall]
  simp

/-- Proposition 21.9. The intersection refers to the same contracts as
in 13.9. Membership in it is a condition, not an existence assertion. -/
theorem truth_and_safety (safe : M → Set A) (m : M) (initial : m ∈ B)
    (compatible : ∀ k, obs k ∈ (tests k).answers m) :
    Antitone (remaining B tests obs) ∧ ∀ n,
      m ∈ remaining B tests obs n ∧ (remaining B tests obs n).Nonempty ∧
      commonActions (remaining B tests obs n : Set M) safe ⊆ safe m := by
  refine ⟨decreasing B tests obs, fun n => ?_⟩
  have hm := (mem_remaining B tests obs m n).mpr ⟨initial, fun k _ => compatible k⟩
  refine ⟨hm, ⟨m, hm⟩, fun a ha => ?_⟩
  exact Set.mem_iInter₂.mp ha m hm

theorem common_grows (safe : M → Set A) {i j : ℕ} (h : i ≤ j) :
    commonActions (remaining B tests obs i : Set M) safe ⊆
      commonActions (remaining B tests obs j : Set M) safe :=
  commonActions_refinement (Finset.coe_subset.mpr (decreasing B tests obs h)) safe

end History

open Classical in
/-- Different responses that give the same nonempty update count once.
There are only finitely many distinct updates, even for real responses. -/
def branches : Finset (Finset M) :=
  B.powerset.filter fun C => C.Nonempty ∧ ∃ y, update B e y = C

theorem mem_branches (C : Finset M) :
    C ∈ branches B e ↔ C.Nonempty ∧ ∃ y, update B e y = C := by
  classical
  rw [branches, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨y, rfl⟩ := h.2
  exact update_subset B e y

theorem branches_nonempty (ne : B.Nonempty) : (branches B e).Nonempty := by
  obtain ⟨m, hm⟩ := ne
  obtain ⟨y, hy⟩ := e.possible m
  exact ⟨update B e y, (mem_branches B e _).mpr
    ⟨⟨m, (mem_update B e y m).mpr ⟨hm, hy⟩⟩, y, rfl⟩⟩

variable (L : M → A → ℝ)

/-- Only nonempty classes enter the decision problem. -/
def worst (a : A) := sSup ((fun m => L m a) '' (B : Set M))

def minimax := sInf (Set.range (worst B L))

def HasMinimum : Prop := ∃ a, ∀ b, worst B L a ≤ worst B L b

theorem finite_minimum [Finite A] [Nonempty A] : HasMinimum B L := by
  let := Fintype.ofFinite A
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (worst B L) Finset.univ_nonempty
  exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩

theorem minimax_attained (h : HasMinimum B L) :
    IsLeast (Set.range (worst B L)) (minimax B L) := by
  obtain ⟨a, ha⟩ := h
  have least : IsLeast (Set.range (worst B L)) (worst B L a) := by
    refine ⟨Set.mem_range_self a, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact ha b
  rw [minimax, least.csInf_eq]
  exact least

theorem worst_mono {C : Finset M} (ne : C.Nonempty) (sub : C ⊆ B) (a : A) :
    worst C L a ≤ worst B L a :=
  csSup_le_csSup (B.finite_toSet.image _).bddAbove
    ((Finset.coe_nonempty.mpr ne).image _) (Set.image_mono (Finset.coe_subset.mpr sub))

theorem minimax_mono {C : Finset M} (ne : C.Nonempty) (sub : C ⊆ B)
    (prior : HasMinimum B L) (post : HasMinimum C L) :
    minimax C L ≤ minimax B L := by
  obtain ⟨a, ha⟩ := (minimax_attained B L prior).1
  exact ((minimax_attained C L post).2 (Set.mem_range_self a)).trans
    ((worst_mono B L ne sub a).trans_eq ha)

/-- The worst response is taken only over nonempty updated classes. -/
def after (ne : B.Nonempty) :=
  (branches B e).sup' (branches_nonempty B e ne) (fun C => minimax C L)

theorem after_is_max (ne : B.Nonempty) :
    IsGreatest {r | ∃ y, (update B e y).Nonempty ∧ minimax (update B e y) L = r}
      (after B e L ne) := by
  constructor
  · obtain ⟨C, hC, eq⟩ := Finset.exists_mem_eq_sup' (branches_nonempty B e ne)
      (fun C => minimax C L)
    obtain ⟨ok, y, rfl⟩ := (mem_branches B e C).mp hC
    exact ⟨y, ok, eq.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Finset.le_sup' (fun C => minimax C L)
      ((mem_branches B e _).mpr ⟨hy, y, rfl⟩)

/-- Proposition 21.10 with arbitrary common actions whenever the stated
minima exist. No response probabilities or finiteness of Y are required. -/
theorem pure_information_of_minima (ne : B.Nonempty) (prior : HasMinimum B L)
    (post : ∀ y, (update B e y).Nonempty → HasMinimum (update B e y) L) :
    after B e L ne ≤ minimax B L := by
  obtain ⟨y, hy, eq⟩ := (after_is_max B e L ne).1
  exact eq ▸ minimax_mono B L hy (update_subset B e y) prior (post y hy)

section FiniteActions
variable [Finite A] [Nonempty A]

/-- Proposition 21.10 for the finite nonempty common action set of I14. -/
theorem pure_information (ne : B.Nonempty) : after B e L ne ≤ minimax B L :=
  pure_information_of_minima B e L ne (finite_minimum B L) (fun _ _ => finite_minimum _ _)

theorem history_minimax (tests : ℕ → Experiment M Y) (obs : ℕ → Y)
    {i j : ℕ} (h : i ≤ j) (ne : (remaining B tests obs j).Nonempty) :
    minimax (remaining B tests obs j) L ≤ minimax (remaining B tests obs i) L :=
  minimax_mono _ L ne (decreasing B tests obs h) (finite_minimum _ _) (finite_minimum _ _)

/-- The minimax cost is strictly below a threshold exactly when a single
action beats that threshold in every model in the class. -/
theorem minimax_lt_iff (ne : B.Nonempty) (r : ℝ) :
    minimax B L < r ↔ ∃ a, ∀ m ∈ B, L m a < r := by
  have least := minimax_attained B L (finite_minimum B L)
  constructor
  · intro lt
    obtain ⟨a, ha⟩ := least.1
    refine ⟨a, fun m hm => ?_⟩
    have le : L m a ≤ worst B L a :=
      le_csSup (B.finite_toSet.image _).bddAbove (Set.mem_image_of_mem _ hm)
    exact (le.trans_eq ha).trans_lt lt
  · rintro ⟨a, h⟩
    obtain ⟨m, hm, high⟩ := B.exists_max_image (fun x => L x a) ne
    have le : worst B L a ≤ L m a := by
      refine csSup_le ((Finset.coe_nonempty.mpr ne).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact high x hx
    exact (least.2 (Set.mem_range_self a)).trans_lt (le.trans_lt (h m hm))

/-- Strict improvement requires a suitable action for every possible
response. The action may depend on the response, but not on the model. -/
theorem strict_gain_iff (ne : B.Nonempty) :
    after B e L ne < minimax B L ↔
      ∀ y, (update B e y).Nonempty →
        ∃ a, ∀ m ∈ update B e y, L m a < minimax B L := by
  have top := after_is_max B e L ne
  constructor
  · intro h y hy
    exact (minimax_lt_iff _ L hy _).mp ((top.2 ⟨y, hy, rfl⟩).trans_lt h)
  · intro h
    obtain ⟨y, hy, eq⟩ := top.1
    rw [← eq]
    exact (minimax_lt_iff _ L hy _).mpr (h y hy)

/-- A single possible response compatible with all the models is enough
to rule out a strict worst-case improvement. -/
theorem no_gain_of_common_response (ne : B.Nonempty) (y : Y)
    (all : ∀ m ∈ B, y ∈ e.answers m) : after B e L ne = minimax B L := by
  have eq : update B e y = B := Finset.Subset.antisymm (update_subset B e y)
    (fun m hm => (mem_update B e y m).mpr ⟨hm, all m hm⟩)
  refine le_antisymm (pure_information B e L ne) ((after_is_max B e L ne).2 ?_)
  exact ⟨y, eq.symm ▸ ne, by rw [eq]⟩

end FiniteActions

/-- Duplicating model labels without changing the set of cost vectors
has no effect on the minimax calculation. -/
theorem minimax_congr {N : Type*} (C : Finset N) (K : N → A → ℝ)
    (same : L '' (B : Set M) = K '' (C : Set N)) :
    minimax B L = minimax C K := by
  have eq : worst B L = worst C K := by
    funext a
    have projected := congrArg (Set.image (fun v : A → ℝ => v a)) same
    simp only [Set.image_image] at projected
    exact congrArg sSup projected
  rw [minimax, minimax, eq]


section Support
variable [Fintype M] [Fintype Y] (p : TST.Experiment M Y)

/-- Special case where the declared responses are precisely the support
of the likelihood. General robust envelopes need no probabilistic model. -/
def ofLikelihood : Experiment M Y where
  answers m := {y | 0 < p.likelihood m y}
  possible m := by
    have pos : 0 < ∑ y, p.likelihood m y := by rw [p.likelihood_sum]; exact zero_lt_one
    obtain ⟨y, _, hy⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun y _ => p.likelihood_nonneg m y).mp pos
    exact ⟨y, hy⟩

theorem posterior_support (y : Y) (hy : 0 < p.predictive y) (m : M) :
    m ∈ update (Finset.univ.filter fun x => 0 < p.prior x) (ofLikelihood p) y ↔
      0 < p.posterior y m := by
  simp only [mem_update, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← mul_pos_iff_of_pos_left (b := p.posterior y m) hy, p.bayes, TST.Experiment.joint]
  change 0 < p.prior m ∧ 0 < p.likelihood m y ↔ _
  rcases (p.prior_nonneg m).eq_or_lt with hz | hp
  · simp [← hz]
  · simp [hp, mul_pos_iff_of_pos_left hp]

end Support

/-- In the binary example of 21.1, false identifies the model, while
true remains compatible with both. The experiment is informative yet
neither the Bayes nor the minimax classification cost improves. -/
theorem informative_without_gain :
    let p := TST.Experiment.surprise
    let B := (Finset.univ : Finset Bool)
    0 < p.information ∧ Decision.voi Decision.errorLoss p = 0 ∧
    update B (ofLikelihood p) false = {false} ∧
    after B (ofLikelihood p) Decision.errorLoss Finset.univ_nonempty =
      minimax B Decision.errorLoss := by
  refine ⟨Decision.information_without_value.1, Decision.information_without_value.2, ?_, ?_⟩
  · ext m
    cases m <;> norm_num [mem_update, ofLikelihood, TST.Experiment.surprise]
  · apply no_gain_of_common_response _ _ _ Finset.univ_nonempty true
    intro m _
    cases m <;> norm_num [ofLikelihood, TST.Experiment.surprise]

end TST.RobustDecision
