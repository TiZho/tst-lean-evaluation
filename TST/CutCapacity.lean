module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.Capacity
open Finset

variable {J I : Type*} [DecidableEq J]

/-- A resource contributes once if it can serve at least one type in A. -/
def contribution (B : Finset J) (c : ℝ) (A : Finset J) :=
  if (A ∩ B).Nonempty then c else 0

def cutOn (p : I → Finset J) (c : I → ℝ) (S : Finset I) (A : Finset J) :=
  ∑ i ∈ S, contribution (p i) (c i) A

def demand (d : J → ℝ) (A : Finset J) := ∑ j ∈ A, d j

variable {p : I → Finset J} {c : I → ℝ} {S : Finset I} {d : J → ℝ}

@[simp] theorem cut_empty (p : I → Finset J) (c : I → ℝ) (S : Finset I) :
    cutOn p c S ∅ = 0 := by simp [cutOn, contribution]

theorem cut_mono (hc : 0 ≤ c) (p : I → Finset J) (S : Finset I) :
    Monotone (cutOn p c S) := by
  intro A B sub
  apply sum_le_sum
  intro i _
  unfold contribution
  split
  next h => rw [ite_eq_left (h.mono (inter_subset_inter sub (Subset.refl _)))]
  next => split <;> first | exact hc i | exact le_rfl

theorem cut_nonneg (hc : 0 ≤ c) (p : I → Finset J) (S : Finset I) (A : Finset J) :
    0 ≤ cutOn p c S A := by
  simpa only [cut_empty] using cut_mono hc p S (empty_subset A)

theorem submodular (hc : 0 ≤ c) (p : I → Finset J) (S : Finset I) (A B : Finset J) :
    cutOn p c S (A ∪ B) + cutOn p c S (A ∩ B) ≤ cutOn p c S A + cutOn p c S B := by
  unfold cutOn
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have union : ((A ∪ B) ∩ p i).Nonempty ↔ (A ∩ p i).Nonempty ∨ (B ∩ p i).Nonempty := by
    rw [union_inter_distrib_right, union_nonempty]
  have both : ((A ∩ B) ∩ p i).Nonempty → (A ∩ p i).Nonempty ∧ (B ∩ p i).Nonempty :=
    fun h => ⟨h.mono (inter_subset_inter inter_subset_left (Subset.refl _)),
      h.mono (inter_subset_inter inter_subset_right (Subset.refl _))⟩
  unfold contribution
  rw [if_congr union rfl rfl]
  have pos : 0 ≤ c i := hc i
  split_ifs <;> first | linarith | tauto

/-- Cut inequalities on a subset of resources. -/
def Fits (p : I → Finset J) (c : I → ℝ) (S : Finset I) (d : J → ℝ) : Prop :=
  ∀ A, demand d A ≤ cutOn p c S A

/-- Tight cuts are closed under union by submodularity. -/
theorem tight_union (hc : 0 ≤ c) (fit : Fits p c S d) {A B : Finset J}
    (a : demand d A = cutOn p c S A) (b : demand d B = cutOn p c S B) :
    demand d (A ∪ B) = cutOn p c S (A ∪ B) := by
  have add : demand d (A ∪ B) + demand d (A ∩ B) = demand d A + demand d B :=
    sum_union_inter
  exact le_antisymm (fit _) (by linarith [fit (A ∩ B), submodular hc p S A B])

variable [Fintype J]

/-- Increase each coordinate up to its demand or until a cut is tight.
One tight cut contains all residual demand on the visited coordinates. -/
private theorem saturate (hc : 0 ≤ c) {base : J → ℝ} (low : base ≤ d)
    (start : Fits p c S base) (visited : Finset J) :
    ∃ x : J → ℝ, base ≤ x ∧ x ≤ d ∧ Fits p c S x ∧
      ∃ A, demand x A = cutOn p c S A ∧ ∀ j ∈ visited, j ∉ A → x j = d j := by
  induction visited using Finset.induction_on with
  | empty => exact ⟨base, le_rfl, low, start, ∅, by simp [demand], by simp⟩
  | @insert j V _ ih =>
    obtain ⟨x, xl, xu, fit, A, ha, done⟩ := ih
    let slack (B : Finset J) := cutOn p c S B - demand x B
    let family := univ.filter (fun B : Finset J => j ∈ B)
    have ne : family.Nonempty := ⟨{j}, by simp [family]⟩
    obtain ⟨B, hb, best⟩ := family.exists_min_image slack ne
    have jb := (mem_filter.mp hb).2
    let δ := min (d j - x j) (slack B)
    let y (k : J) := x k + if k = j then δ else 0
    have pos : 0 ≤ δ := le_min (sub_nonneg.mpr (xu j)) (sub_nonneg.mpr (fit B))
    have xy : x ≤ y := by
      intro k
      simp only [y, le_add_iff_nonneg_right]
      split <;> first | exact pos | exact le_rfl
    have upper : y ≤ d := by
      intro k
      by_cases h : k = j
      · subst k
        simp only [y, ite_true]
        exact add_le_of_le_sub_left (min_le_left _ _)
      · simpa [y, h] using xu k
    have change (C : Finset J) :
        demand y C = demand x C + if j ∈ C then δ else 0 := by
      simp [demand, y, sum_add_distrib, Finset.sum_ite_eq']
    have fits : Fits p c S y := by
      intro C
      rw [change]
      split
      next h =>
        have bound : δ ≤ slack C := (min_le_right _ _).trans
          (best C (mem_filter.mpr ⟨mem_univ _, h⟩))
        exact add_le_of_le_sub_left bound
      next => simpa using fit C
    have tight : demand y A = cutOn p c S A := by
      refine le_antisymm (fits _) ?_
      rw [← ha]
      exact sum_le_sum fun k _ => xy k
    refine ⟨y, xl.trans xy, upper, fits, ?_⟩
    by_cases full : y j = d j
    · refine ⟨A, tight, fun k hk ha' => ?_⟩
      rcases mem_insert.mp hk with rfl | old
      · exact full
      · exact le_antisymm (upper k) ((done k old ha').symm.le.trans (xy k))
    · have δb : δ = slack B := by
        apply min_eq_right
        by_contra! h
        apply full
        simp [y, δ, min_eq_left h.le]
      have tightB : demand y B = cutOn p c S B := by
        rw [change, ite_eq_left jb, δb]
        unfold slack
        linarith
      refine ⟨A ∪ B, tight_union hc fits tight tightB, fun k hk out => ?_⟩
      have kj : k ≠ j := by rintro rfl; exact out (mem_union_right _ jb)
      have old := done k (mem_of_mem_insert_of_ne hk kj) (fun h => out (mem_union_left _ h))
      exact le_antisymm (upper k) (old.symm.le.trans (xy k))

/-- Remove one resource. The other resources first cover every type that
cannot use it, then absorb as much of the remaining demand as possible. -/
private theorem remove_one [DecidableEq I] {i : I} (hi : i ∉ S)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (fit : Fits p c (insert i S) d) :
    ∃ x : J → ℝ, 0 ≤ x ∧ x ≤ d ∧ Fits p c S x ∧
      (∀ j, j ∉ p i → x j = d j) ∧ (∑ j, (d j - x j)) ≤ c i := by
  let base (j : J) := if j ∉ p i then d j else 0
  have low : base ≤ d := by
    intro j
    unfold base
    split <;> first | exact le_rfl | exact hd j
  have start : Fits p c S base := by
    intro A
    let B := A.filter fun j => j ∉ p i
    have vol : demand base A = demand d B := by simp only [demand, B, sum_filter, base]
    have disjoint : ¬ (B ∩ p i).Nonempty := by
      rintro ⟨j, hj⟩
      exact (mem_filter.mp (mem_inter.mp hj).1).2 (mem_inter.mp hj).2
    have e : cutOn p c (insert i S) B = cutOn p c S B := by
      rw [cutOn, sum_insert hi, contribution, ite_eq_right disjoint, zero_add]
      rfl
    rw [vol]
    exact (fit B).trans (e.le.trans (cut_mono hc p S (filter_subset _ A)))
  obtain ⟨x, xl, xu, good, A, ha, done⟩ := saturate hc low start univ
  have nonneg : 0 ≤ base := by
    intro j
    unfold base
    split <;> first | exact hd j | exact le_rfl
  refine ⟨x, nonneg.trans xl, xu, good, fun j hj => ?_, ?_⟩
  · exact le_antisymm (xu j) (by simpa [base, hj] using xl j)
  · have total : (∑ j, (d j - x j)) = demand d A - demand x A := by
      unfold demand
      rw [← sum_sub_distrib]
      exact (sum_subset (subset_univ A) fun j hj out => sub_eq_zero.mpr (done j hj out).symm).symm
    have bound := fit A
    rw [cutOn, sum_insert hi] at bound
    have le : contribution (p i) (c i) A ≤ c i := by
      unfold contribution
      split <;> first | exact le_rfl | exact hc i
    rw [total, ha]
    unfold cutOn
    linarith

/-- All assignments are supported on allowed edges. -/
structure Routing (p : I → Finset J) (S : Finset I) (d : J → ℝ) (f : J → I → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ f j i
  support : ∀ j i, j ∉ p i → f j i = 0
  volume : ∀ j, ∑ i ∈ S, f j i = d j

def load (f : J → I → ℝ) (i : I) := ∑ j, f j i

theorem routing_of_cuts (hc : 0 ≤ c) (hd : 0 ≤ d) (fit : Fits p c S d) :
    ∃ f, Routing p S d f ∧ load f ≤ c := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨0, ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun j => ?_⟩, fun i => ?_⟩
    · have h : d j ≤ 0 := by simpa [demand, cutOn] using fit {j}
      simpa using (le_antisymm (show 0 ≤ d j from hd j) h)
    · simpa [load] using hc i
  | @insert i S hi ih =>
    obtain ⟨x, hx, upper, good, fixed, residual⟩ := remove_one hi hc hd fit
    obtain ⟨f, route, cap⟩ := ih hx good
    let g (j : J) (k : I) := if k = i then d j - x j else f j k
    refine ⟨g, ⟨fun j k => ?_, fun j k out => ?_, fun j => ?_⟩, fun k => ?_⟩
    · unfold g
      split
      · exact sub_nonneg.mpr (upper j)
      · exact route.nonneg _ _
    · by_cases eq : k = i
      · subst k
        simp [g, fixed j out]
      · simp [g, eq, route.support j k out]
    · have old : ∑ k ∈ S, g j k = x j := by
        refine Eq.trans (sum_congr rfl fun k hk => ?_) (route.volume j)
        simp [g, ne_of_mem_of_not_mem hk hi]
      rw [sum_insert hi, old]
      simp [g]
    · by_cases eq : k = i
      · subst k
        simpa [load, g] using residual
      · simpa [load, g, eq] using cap k

theorem cuts_of_routing {f : J → I → ℝ} (route : Routing p S d f) (cap : load f ≤ c) :
    Fits p c S d := by
  intro A
  unfold demand cutOn
  simp_rw [← route.volume]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  unfold contribution
  split
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun j _ _ => route.nonneg j i)).trans (cap i)
  next h =>
    exact le_of_eq (sum_eq_zero fun j hj =>
      route.support j i (fun edge => h ⟨j, mem_inter.mpr ⟨hj, edge⟩⟩))

variable [Fintype I]

def cut (p : I → Finset J) (c : I → ℝ) := cutOn p c univ

def feasible (p : I → Finset J) (c : I → ℝ) : Set (J → ℝ) :=
  {d | ∃ f, Routing p univ d f ∧ load f ≤ c}

omit [DecidableEq J] in
theorem feasible_nonneg (h : d ∈ feasible p c) : 0 ≤ d := by
  obtain ⟨f, route, _⟩ := h
  intro j
  rw [← route.volume]
  exact sum_nonneg fun i _ => route.nonneg j i

/-- Theorem 28.1. Zero capacities are also allowed, including at scale zero. -/
theorem feasible_iff (hc : 0 ≤ c) (hd : 0 ≤ d) :
    d ∈ feasible p c ↔ ∀ A, demand d A ≤ cut p c A :=
  ⟨fun ⟨_, r, h⟩ => cuts_of_routing r h, routing_of_cuts hc hd⟩

/-- Saturate every resource touching A, using exactly one of its neighbors
in A. The assigned demands may depend on the cut. -/
theorem cut_attained (p : I → Finset J) (hc : 0 ≤ c) (A : Finset J) :
    ∃ d ∈ feasible p c, demand d A = cut p c A := by
  have column (i : I) : ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, j ∉ p i → v j = 0) ∧
      (∑ j, v j) ≤ c i ∧ (∑ j ∈ A, v j) = contribution (p i) (c i) A := by
    unfold contribution
    split
    next h =>
      obtain ⟨k, hk⟩ := h
      obtain ⟨ha, hp⟩ := mem_inter.mp hk
      refine ⟨fun j => if j = k then c i else 0, fun j => ?_, fun j out => ?_, ?_, ?_⟩
      · dsimp only
        split <;> first | exact hc i | exact le_rfl
      · exact ite_eq_right (show j ≠ k from fun e => out (e.symm ▸ hp))
      · simp [Finset.sum_ite_eq']
      · simp [Finset.sum_ite_eq', ha]
    next =>
      exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, by simpa using hc i, by simp⟩
  choose v hv using column
  refine ⟨fun j => ∑ i, v i j, ⟨fun j i => v i j, ⟨fun j i => (hv i).1 j,
    fun j i => (hv i).2.1 j, fun _ => rfl⟩, fun i => (hv i).2.2.1⟩, ?_⟩
  unfold demand cut cutOn
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (hv i).2.2.2

theorem maximal_demand (p : I → Finset J) (hc : 0 ≤ c) (A : Finset J) :
    IsGreatest ((fun d => demand d A) '' feasible p c) (cut p c A) := by
  refine ⟨cut_attained p hc A, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact (feasible_iff hc (feasible_nonneg hd)).mp hd A

/-- Theorem 28.2. The two resource spaces need not coincide. -/
theorem signature_complete {K : Type*} [Fintype K] {q : K → Finset J} {b : K → ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) :
    feasible p c = feasible q b ↔ cut p c = cut q b := by
  constructor
  · intro eq
    funext A
    have h := maximal_demand p hc A
    rw [eq] at h
    exact h.unique (maximal_demand q hb A)
  · intro eq
    ext d
    constructor
    · intro hd
      rw [feasible_iff hb (feasible_nonneg hd), ← eq]
      exact (feasible_iff hc (feasible_nonneg hd)).mp hd
    · intro hd
      rw [feasible_iff hc (feasible_nonneg hd), eq]
      exact (feasible_iff hb (feasible_nonneg hd)).mp hd

end TST.Capacity
