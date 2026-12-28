module

public import TST.V10.Observation
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Observation
open Finset

variable {I J : Type*} (jobs : Finset J) (E : J → I → Prop) (finish : J → ℝ)
  (s : ℝ)

/-- On a binary channel record the answers different from the clear-world
answer. Delivery times are known and independent of the world. -/
def history (t : ℝ) (x : Option I) : Set J :=
  {j | j ∈ jobs ∧ finish j ≤ t ∧ x.elim False (E j)}

open scoped Classical in
def first (i : I) :=
  (insert s ((jobs.filter (fun j => E j i)).image finish)).min' (insert_nonempty _ _)

theorem first_le (i : I) (t : ℝ) :
    first jobs E finish s i ≤ t ↔ s ≤ t ∨ ∃ j ∈ jobs, E j i ∧ finish j ≤ t := by
  classical
  have min_iff (S : Finset ℝ) (hne : S.Nonempty) :
      S.min' hne ≤ t ↔ ∃ z ∈ S, z ≤ t :=
    ⟨fun h => ⟨_,min'_mem _ _,h⟩,fun ⟨_,hz,h⟩ => (min'_le _ _ hz).trans h⟩
  simp only [first, min_iff, mem_insert, mem_image, mem_filter]
  constructor
  · rintro ⟨_,rfl | ⟨j,⟨hj,hit⟩,rfl⟩,le⟩
    · exact Or.inl le
    · exact Or.inr ⟨j,hj,hit,le⟩
  · rintro (le | ⟨j,hj,hit,le⟩)
    · exact ⟨s,Or.inl rfl,le⟩
    · exact ⟨_,Or.inr ⟨j,⟨hj,hit⟩,rfl⟩,le⟩

theorem first_dates : Dates (history jobs E finish) s (first jobs E finish s) := by
  intro i t
  rw [first_le]
  apply or_congr_right
  have empty : history jobs E finish t none = ∅ := by ext; simp [history]
  rw [empty, ← Set.nonempty_iff_ne_empty]
  exact ⟨fun ⟨j,h,e,f⟩ => ⟨j,h,f,e⟩, fun ⟨j,h,f,e⟩ => ⟨j,h,e,f⟩⟩

theorem first_nonneg (hs : 0 ≤ s) (hf : ∀ j ∈ jobs, 0 ≤ finish j) :
    0 ≤ first jobs E finish s := by
  intro i
  have h := (first_le jobs E finish s i _).mp le_rfl
  rcases h with a | ⟨j,hj,_,le⟩
  · exact hs.trans a
  · exact (hf j hj).trans le

variable [Fintype I] [Nonempty I] {T : I → ℝ} {c m : ℝ}

/-- Theorem 4.5, equation (6), including the exact service boundary. -/
theorem coverage :
    m ≤ margin T (first jobs E finish s) c ↔
      ∀ i, T i - c - m < s → ∃ j ∈ jobs, E j i ∧ finish j ≤ T i - c - m := by
  rw [target]
  apply forall_congr'
  intro i
  rw [show first jobs E finish s i + c + m ≤ T i ↔
          first jobs E finish s i ≤ T i - c - m by constructor <;> intro h <;> linarith,
      first_le, ← not_lt, or_iff_not_imp_left, not_not]

theorem policy_iff_cover (hs : 0 ≤ s) (hf : ∀ j ∈ jobs, 0 ≤ finish j) :
    Policy (history jobs E finish) T s c m ↔
      ∀ i, T i - c - m < s → ∃ j ∈ jobs, E j i ∧ finish j ≤ T i - c - m := by
  rw [resolves_iff hs (first_nonneg jobs E finish s hs hf) (first_dates jobs E finish s),
    coverage]

theorem add_channels (T : I → ℝ) (c : ℝ) {more : Finset J} (sub : jobs ⊆ more) :
    margin T (first jobs E finish s) c ≤ margin T (first more E finish s) c := by
  apply earlier
  intro i
  rw [first_le]
  exact ((first_le jobs E finish s i _).mp le_rfl).imp_right
    fun ⟨j,hj,h⟩ => ⟨j,sub hj,h⟩

/-- Equation (4) has an attained last launch whenever at least one
answer is required and all those answers are available. Negative bounds
are retained here; they exclude all nonnegative launch times. -/
theorem latest_launch (delay : I → Option ℝ)
    (needed : ∃ i, T i - c - m < s)
    (available : ∀ i, T i - c - m < s → ∃ d, delay i = some d) :
    ∃ i d, T i - c - m < s ∧ delay i = some d ∧
      IsGreatest {t | m ≤ margin T (launch s t delay) c} (T i - c - m - d) := by
  classical
  let D := univ.filter fun i => T i - c - m < s
  obtain ⟨k,hk⟩ := needed
  have ne : D.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let date (i : I) := T i - c - m - (delay i).getD 0
  obtain ⟨i,hi,firstBound⟩ := exists_min_image D date ne
  obtain ⟨d,hd⟩ := available i (mem_filter.mp hi).2
  refine ⟨i,d,(mem_filter.mp hi).2,hd, (launch_iff delay _).mpr ?_,?_⟩
  · intro j hj
    obtain ⟨e,he⟩ := available j hj
    refine ⟨e,he,?_⟩
    simpa [date,hd,he] using firstBound j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  · intro t h
    obtain ⟨e,eq,bound⟩ := (launch_iff delay t).mp h i (mem_filter.mp hi).2
    exact (Option.some.inj (eq.symm.trans hd)) ▸ bound

end TST.V10.Observation
