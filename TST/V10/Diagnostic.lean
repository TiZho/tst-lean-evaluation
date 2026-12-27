module

public import TST.CutPeak
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace TST.V10.Diagnostic
open Finset Capacity

variable {X K C D : Type*} [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]
  [Fintype C] [DecidableEq C] [DecidableEq D]

/-- P k i is the entire observation history available at phase k in scenario i.
Unused labels are allowed. A single volume vector is chosen per dated history. -/
def cell (P : K → X → C) (a : K × C) := univ.filter fun i => P a.1 i = a.2

def Policy (P : K → X → C) (h : K → ℝ) (q : X → ℝ) (R : ℝ) : Prop :=
  ∃ f : X → K × C → ℝ, (∀ i a, 0 ≤ f i a) ∧
    (∀ i a, P a.1 i ≠ a.2 → f i a = 0) ∧
    (∀ a, ∑ i, f i a ≤ R * h a.1) ∧ (∀ i, q i ≤ ∑ a, f i a)

/-- Count each history meeting the cut once, regardless of its multiplicity. -/
def duration (P : K → X → C) (h : K → ℝ) (A : Finset X) : ℝ :=
  ∑ k, h k * (A.image (P k)).card

def rate (P : K → X → C) (h : K → ℝ) (q : X → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun A => demand q A / duration P h A

variable {P : K → X → C} {Q : K → X → D} {h : K → ℝ} {q : X → ℝ} {R : ℝ}

omit [DecidableEq X] [Fintype X] [Fintype C] in
theorem duration_pos (hh : ∀ k, 0 < h k) {A : Finset X} (ne : A.Nonempty) :
    0 < duration P h A := by
  apply sum_pos _ univ_nonempty
  intro k _
  exact mul_pos (hh k) (Nat.cast_pos.mpr (card_pos.mpr (ne.image _)))

omit [Nonempty K] in
theorem history_cut (P : K → X → C) (h : K → ℝ) (A : Finset X) :
    cut (cell P) (fun a => h a.1) A = duration P h A := by
  unfold cut cutOn duration
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  have meets (c : C) : (A ∩ cell P (k,c)).Nonempty ↔ c ∈ A.image (P k) := by
    simp [Finset.Nonempty, cell]
  simp only [contribution, meets, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, mul_comm]

omit [Nonempty K] in
theorem policy_iff_cuts (hh : ∀ k, 0 < h k) (hq : 0 ≤ q) (hr : 0 ≤ R) :
    Policy P h q R ↔ ∀ A, demand q A ≤ R * duration P h A := by
  let c : K × C → ℝ := fun a => R * h a.1
  have cap (A) : cut (cell P) c A = R * duration P h A := by
    rw [← history_cut, ← cut_scale]
  constructor
  · rintro ⟨f, nn, supp, budget, deliver⟩ A
    have route : Routing (cell P) univ (fun i => ∑ a, f i a) f :=
      ⟨nn, fun i a hi => supp i a (by simpa [cell] using hi), fun _ => rfl⟩
    rw [← cap]
    exact (sum_le_sum fun i _ => deliver i).trans
      (cuts_of_routing route (show load f ≤ c from budget) A)
  · intro cuts
    obtain ⟨f, route, budget⟩ := routing_of_cuts (p := cell P) (S := univ)
      (show 0 ≤ c from fun a => mul_nonneg hr (hh a.1).le) hq
      (fun A => (cuts A).trans_eq (cap A).symm)
    exact ⟨f, route.nonneg, fun i a hi => route.support i a (by simpa [cell] using hi),
      budget, fun i => (route.volume i).ge⟩

omit [DecidableEq X] [Fintype C] in
theorem rate_le (hh : ∀ k, 0 < h k) (hr : 0 ≤ R) :
    rate P h q ≤ R ↔ ∀ A, demand q A ≤ R * duration P h A := by
  simp only [rate, sup'_le_iff, mem_univ, forall_const]
  apply forall_congr'
  intro A
  by_cases ne : A.Nonempty
  · exact div_le_iff₀ (duration_pos hh ne)
  · simp [not_nonempty_iff_eq_empty.mp ne, demand, duration, hr]

/-- Note 01, theorem 1. The empty cut contributes zero, even for zero demand. -/
theorem policy_iff_rate (hh : ∀ k, 0 < h k) (hq : 0 ≤ q) (hr : 0 ≤ R) :
    Policy P h q R ↔ rate P h q ≤ R :=
  (policy_iff_cuts hh hq hr).trans (rate_le hh hr).symm


/-- Forgetting part of the finer history recovers the coarser one. -/
def Refines (Q : K → X → D) (P : K → X → C) : Prop :=
  ∀ k, ∃ forget : D → C, P k = forget ∘ Q k

omit [Fintype X] [DecidableEq X] [Fintype C] [Nonempty K] in
theorem duration_mono (hh : ∀ k, 0 < h k) (ref : Refines Q P) (A : Finset X) :
    duration P h A ≤ duration Q h A := by
  apply sum_le_sum
  intro k _
  obtain ⟨forget, eq⟩ := ref k
  rw [eq, ← image_image]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hh k).le

omit [DecidableEq X] [Fintype C] [Nonempty K] in
theorem ratio_le_rate (P : K → X → C) (h : K → ℝ) (q : X → ℝ) (A : Finset X) :
    demand q A / duration P h A ≤ rate P h q :=
  le_sup' (fun B => demand q B / duration P h B) (mem_univ A)

omit [DecidableEq X] [Fintype C] in
theorem rate_pos (P : K → X → C) (hh : ∀ k, 0 < h k) (hq : 0 ≤ q) (nz : q ≠ 0) :
    0 < rate P h q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  have pos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hi)
  apply lt_of_lt_of_le _ (ratio_le_rate P h q {i})
  exact div_pos (by simpa [demand] using pos) (duration_pos hh (singleton_nonempty i))

omit [DecidableEq X] [Fintype C] in
/-- Note 01, theorem 2. Every formerly binding group must gain duration. -/
theorem refinement_gain (hh : ∀ k, 0 < h k) (hq : 0 ≤ q) (nz : q ≠ 0)
    (ref : Refines Q P) :
    rate Q h q ≤ rate P h q ∧ (rate Q h q < rate P h q ↔
      ∀ A : Finset X, A.Nonempty → demand q A = rate P h q * duration P h A →
        duration P h A < duration Q h A) := by
  have pos := rate_pos P hh hq nz
  have old := (rate_le (P := P) (q := q) hh pos.le).mp le_rfl
  have inc (A) := mul_le_mul_of_nonneg_left (duration_mono hh ref A) pos.le
  refine ⟨(rate_le hh pos.le).mpr (fun A => (old A).trans (inc A)), ?_, ?_⟩
  · intro better A ne eq
    have lt := (div_lt_iff₀ (duration_pos hh ne)).mp
      ((ratio_le_rate Q h q A).trans_lt better)
    rw [eq] at lt
    exact lt_of_mul_lt_mul_left lt pos.le
  · intro gain
    apply (sup'_lt_iff univ_nonempty).mpr
    intro A _
    by_cases ne : A.Nonempty
    · apply (div_lt_iff₀ (duration_pos hh ne)).mpr
      rcases (old A).eq_or_lt with eq | lt
      · exact eq.trans_lt (mul_lt_mul_of_pos_left (gain A ne eq) pos)
      · exact lt.trans_le (inc A)
    · simpa [not_nonempty_iff_eq_empty.mp ne, demand] using pos


omit [DecidableEq X] [Fintype C] in
theorem rate_max [Nonempty X] (P : K → X → C) (hh : ∀ k, 0 < h k) (hq : 0 ≤ q) :
    IsGreatest ((fun A => demand q A / duration P h A) '' {A | A.Nonempty}) (rate P h q) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, _, eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun A => demand q A / duration P h A)
    by_cases ne : A.Nonempty
    · exact ⟨A, ne, eq.symm⟩
    have zero : rate P h q = 0 := eq.trans (by simp [not_nonempty_iff_eq_empty.mp ne, demand])
    refine ⟨univ, univ_nonempty, le_antisymm (ratio_le_rate P h q univ) ?_⟩
    rw [zero]
    exact div_nonneg (sum_nonneg fun i _ => hq i) (duration_pos hh univ_nonempty).le
  · rintro _ ⟨A, _, rfl⟩
    exact ratio_le_rate P h q A

omit [Fintype X] [DecidableEq X] [Fintype C] [Nonempty K] in
/-- Operational form of the strict duration test on each active cut. -/
theorem gain_iff_pair (hh : ∀ k, 0 < h k) (ref : Refines Q P) (A : Finset X) :
    duration P h A < duration Q h A ↔
      ∃ k i j, i ∈ A ∧ j ∈ A ∧ P k i = P k j ∧ Q k i ≠ Q k j := by
  constructor
  · intro lt
    by_contra no
    apply lt.not_ge
    apply sum_le_sum
    intro k _
    obtain ⟨f, eq⟩ := ref k
    have inj : Set.InjOn f ↑(A.image (Q k)) := by
      intro x hx y hy same
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact Decidable.byContradiction fun diff =>
        no ⟨k, i, j, hi, hj, by rw [eq]; exact same, diff⟩
    rw [eq, ← image_image, card_image_iff.mpr inj]
  · rintro ⟨k, i, j, hi, hj, eq, diff⟩
    apply sum_lt_sum
    · intro l _
      obtain ⟨f, e⟩ := ref l
      rw [e, ← image_image]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hh l).le
    · refine ⟨k, mem_univ _, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr ?_) (hh k)⟩
      obtain ⟨f, e⟩ := ref k
      rw [e, ← image_image]
      apply lt_of_le_of_ne card_image_le
      intro same
      rw [e] at eq
      exact diff ((card_image_iff.mp same) (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) eq)

end TST.V10.Diagnostic
