module

public import TST.V10.Coverage
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Processor
open Finset

/-! Note 04, equation (7). I indexes the required dangers, J the catalogue.
A serial program selects jobs and gives them distinct keys. It runs without
idle time from date zero. Work is counted once per job, not per danger. -/
variable {I J : Type*} [LinearOrder J]
  {w : J → ℝ} {b : I → ℝ} {R : ℝ} {E : J → I → Prop}

def load (S : Finset J) (key : J → ℝ ×ₗ J) (w : J → ℝ) (j : J) :=
  ∑ k ∈ S.filter (fun k => key k ≤ key j), w k

def Program (w : J → ℝ) (E : J → I → Prop) (b : I → ℝ) (R : ℝ) :=
  ∃ (S : Finset J) (key : J → ℝ ×ₗ J), Function.Injective key ∧
    ∀ i, ∃ j ∈ S, E j i ∧ load S key w j ≤ R * b i

/-- Equation (7) uses the reduced set of required dangers. This connects
the actual completion times of a program back to the causal contract. -/
theorem program_iff_policy [Fintype I] [Nonempty I] {T : I → ℝ} {s c m : ℝ}
    (hs : 0 ≤ s) (hr : 0 < R) (hw : ∀ j, 0 ≤ w j) :
    Program w (fun j (i : {i // T i - c - m < s}) => E j i.val)
      (fun i => T i.val - c - m) R ↔
    ∃ (S : Finset J) (key : J → ℝ ×ₗ J), Function.Injective key ∧
      Observation.Policy (Observation.history S E (fun j => load S key w j / R)) T s c m := by
  unfold Program
  apply exists_congr
  intro S
  apply exists_congr
  intro key
  rw [Observation.policy_iff_cover S E (fun j => load S key w j / R) s hs
    (fun _ _ => div_nonneg (sum_nonneg fun j _ => hw j) hr.le)]
  simp only [div_le_iff₀' hr, Subtype.forall]

theorem necessary (hr : 0 ≤ R) (hw : ∀ j, 0 < w j) (p : Program w E b R) (i : I) :
    0 < b i ∧ ∃ j, E j i := by
  obtain ⟨S,key,_,serve⟩ := p
  obtain ⟨j,hj,h,le⟩ := serve i
  have pos : 0 < load S key w j :=
    sum_pos (fun l _ => hw l) ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
  exact ⟨pos_of_mul_pos_right (pos.trans_le le) hr, j,h⟩

variable [Fintype I]

def due (φ : I → J) (b : I → ℝ) (d : ℝ) :=
  (univ.filter fun i => b i ≤ d).image φ

/-- Each prefix can equivalently be indexed by a danger deadline. A job
enters it at the earliest deadline of the dangers assigned to that job. -/
theorem due_iff (φ : I → J) (d : ℝ) (j : J) :
    j ∈ due φ b d ↔ ∃ i, b i ≤ d ∧ φ i = j := by
  simp [due]

theorem serial_iff (hr : 0 ≤ R) (hw : ∀ j, 0 ≤ w j) :
    Program w E b R ↔ ∃ φ : I → J, (∀ i, E (φ i) i) ∧
      ∀ i, ∑ j ∈ due φ b (b i), w j ≤ R * b i := by
  classical
  constructor
  · rintro ⟨S,key,_,serve⟩
    choose φ spec using serve
    refine ⟨φ,fun i => (spec i).2.1,fun i => ?_⟩
    have ne : (univ.filter fun k => b k ≤ b i).Nonempty :=
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    obtain ⟨k,hk,last⟩ := exists_max_image _ (fun x => key (φ x)) ne
    have sub : due φ b (b i) ⊆ S.filter (fun j => key j ≤ key (φ k)) := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := (due_iff φ _ _).mp hj
      exact mem_filter.mpr ⟨(spec l).1,last l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hw j)).trans
      ((spec k).2.2.trans (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 hr))
  · rintro ⟨φ,hit,bound⟩
    let S := univ.image φ
    have first (j : J) : ∃ d : ℝ, j ∈ S →
        (∃ i, φ i = j ∧ b i = d) ∧ ∀ i, φ i = j → d ≤ b i := by
      by_cases hj : j ∈ S
      · obtain ⟨i,hi,eq⟩ := mem_image.mp hj
        obtain ⟨l,hl,least⟩ := exists_min_image (univ.filter fun k => φ k = j) b
          ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
        exact ⟨b l,fun _ => ⟨⟨l,(mem_filter.mp hl).2,rfl⟩,
          fun k h => least k (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩
      exact ⟨0,fun h => (hj h).elim⟩
    choose e he using first
    let key (j : J) := toLex (e j,j)
    refine ⟨S,key,fun _ _ h => congrArg (fun p => (ofLex p).2) h,fun i => ?_⟩
    have mem : φ i ∈ S := mem_image_of_mem _ (mem_univ i)
    refine ⟨φ i,mem,hit i,le_trans ?_ (bound i)⟩
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)
    intro j hj
    obtain ⟨sub,le⟩ := mem_filter.mp hj
    have earlier : e j ≤ e (φ i) := (Prod.Lex.le_iff'.mp le).1
    obtain ⟨l,eq,atTime⟩ := (he j sub).1
    exact (due_iff φ _ _).mpr ⟨l,atTime.trans_le (earlier.trans ((he _ mem).2 i rfl)),eq⟩

variable [Nonempty I]

def peak (φ : I → J) (w : J → ℝ) (b : I → ℝ) :=
  univ.sup' univ_nonempty fun i => (∑ j ∈ due φ b (b i), w j) / b i

theorem rate_iff (hr : 0 ≤ R) (hw : ∀ j, 0 ≤ w j) (hb : ∀ i, 0 < b i) :
    Program w E b R ↔ ∃ φ : I → J, (∀ i, E (φ i) i) ∧ peak φ w b ≤ R := by
  simp only [serial_iff hr hw, peak, sup'_le_iff, mem_univ, forall_const, div_le_iff₀ (hb _)]

theorem minimum_rate [Fintype J] (hw : ∀ j, 0 ≤ w j) (hb : ∀ i, 0 < b i)
    (possible : ∀ i, ∃ j, E j i) :
    ∃ φ : I → J, (∀ i, E (φ i) i) ∧
      IsLeast {r | 0 ≤ r ∧ Program w E b r} (peak φ w b) := by
  classical
  choose ψ hψ using possible
  let A := univ.filter (fun φ : I → J => ∀ i, E (φ i) i)
  obtain ⟨φ,ok,best⟩ := exists_min_image A (fun f => peak f w b)
    ⟨ψ,mem_filter.mpr ⟨mem_univ _,hψ⟩⟩
  have admissible := (mem_filter.mp ok).2
  have pos : 0 ≤ peak φ w b := by
    obtain ⟨i⟩ := ‹Nonempty I›
    unfold peak
    exact le_trans (div_nonneg (sum_nonneg fun j _ => hw j) (hb i).le) (le_sup' (fun k => (∑ j ∈ due φ b (b k), w j) / b k) (mem_univ i))
  refine ⟨φ,admissible,⟨pos,(rate_iff pos hw hb).mpr ⟨φ,admissible,le_rfl⟩⟩,?_⟩
  rintro r ⟨hr,prog⟩
  obtain ⟨f,valid,bound⟩ := (rate_iff hr hw hb).mp prog
  exact (best f (mem_filter.mpr ⟨mem_univ _,valid⟩)).trans bound

end TST.V10.Processor
