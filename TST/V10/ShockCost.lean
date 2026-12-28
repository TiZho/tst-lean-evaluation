module

public import TST.V10.CostLimits
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

open Filter Topology
variable {P E : Type*} [Fintype E] [DecidableEq E]

def mass (w : E → ℝ) (F : Finset E) := ∑ e ∈ F, w e

def live (s : Finset P) (S : P → Finset E) (U : Finset E) :=
  s.filter (fun p => Disjoint (S p) U)

def cheap (s : Finset P) (c : P → ℝ) (b : ℝ) := s.filter (fun p => c p ≤ b)

def shocks (U : Finset E) (w : E → ℝ) (k : ℝ) :=
  univ.filter (fun F : Finset E => Disjoint U F ∧ mass w F ≤ k)

theorem shocks_ne (U : Finset E) (w : E → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    (shocks U w k).Nonempty :=
  ⟨∅, mem_filter.mpr ⟨mem_univ _,disjoint_empty_right _,by simpa [mass] using hk⟩⟩

/-- All intact affordable certificates have at least one unavailable component. -/
def hits (s : Finset P) (S : P → Finset E) (U : Finset E) :=
  ∀ p ∈ s, ¬ Disjoint (S p) U

def radius (s : Finset P) (S : P → Finset E) (U : Finset E) (w : E → ℝ) :=
  price (univ.filter (fun F : Finset E => Disjoint U F ∧ hits s S (U ∪ F))) (mass w)

def worst (s : Finset P) (c : P → ℝ) (S : P → Finset E) (U : Finset E)
    (w : E → ℝ) {k : ℝ} (hk : 0 ≤ k) :=
  (shocks U w k).sup' (shocks_ne U w hk) fun F => price (live s S (U ∪ F)) c

variable (s : Finset P) (c : P → ℝ) (S : P → Finset E) (U : Finset E)
  (w : E → ℝ) {k : ℝ} (hk : 0 ≤ k) (b : ℝ)

omit [Fintype E] in
theorem hits_iff (F : Finset E) :
    hits s S (U ∪ F) ↔ ∀ p ∈ live s S U, ¬ Disjoint (S p) F := by
  simp only [hits,live,mem_filter,disjoint_union_right,not_and,and_imp]

theorem worst_le :
    worst s c S U w hk ≤ ↑b ↔
      ∀ F ∈ shocks U w k, ∃ p ∈ s, Disjoint (S p) (U ∪ F) ∧ c p ≤ b := by
  simp only [worst,sup'_le_iff,price_le,live,mem_filter,and_assoc]

theorem radius_le :
    radius s S U w ≤ ↑k ↔ ∃ F ∈ shocks U w k, hits s S (U ∪ F) := by
  simp only [radius,price_le,shocks,mem_filter,mem_univ,true_and]
  exact exists_congr fun _ => by tauto

/-- 5.7. The witness may depend on the shock. The budget bound is inclusive. -/
theorem duality :
    worst s c S U w hk ≤ ↑b ↔ (k : WithTop ℝ) < radius (cheap s c b) S U w := by
  rw [worst_le,← not_le,radius_le]
  constructor
  · rintro ok ⟨F,hF,h⟩
    obtain ⟨p,hp,d,a⟩ := ok F hF
    exact h p (mem_filter.mpr ⟨hp,a⟩) d
  · intro h F hF
    by_contra fail
    apply h
    refine ⟨F,hF,?_⟩
    intro p hp d
    obtain ⟨hs,hb⟩ := mem_filter.mp hp
    exact fail ⟨p,hs,d,hb⟩

theorem committed_suffices (h : ∃ p ∈ s, c p ≤ b ∧
    ∀ F ∈ shocks U w k, Disjoint (S p) (U ∪ F)) : worst s c S U w hk ≤ ↑b := by
  obtain ⟨p,hp,hb,d⟩ := h
  exact (worst_le s c S U w hk b).mpr fun F hf => ⟨p,hp,d F hf,hb⟩

theorem singleton_shock {F : Finset E} (h : F ∈ shocks U (fun _ => 1) 1) :
    F.card ≤ 1 := by
  have a : mass (fun _ => 1) F ≤ 1 := (mem_filter.mp h).2.2
  simp [mass] at a
  exact_mod_cast a

theorem strict_observation :
    worst univ (fun _ : Bool => 1) (fun p => {p}) ∅ (fun _ => 1)
      (k := 1) (by norm_num) ≤ ↑(1:ℝ) ∧
    ¬ ∃ p : Bool, ∀ F ∈ shocks ∅ (fun _ : Bool => 1) 1, Disjoint ({p} : Finset Bool) F := by
  constructor
  · rw [worst_le]
    intro F hF
    have hc := singleton_shock ∅ hF
    by_cases h : true ∈ F
    · have a : false ∉ F := by
        intro hf
        have hle := card_le_card (show ({false,true} : Finset Bool) ⊆ F from insert_subset hf (singleton_subset_iff.mpr h))
        simp at hle
        omega
      exact ⟨false,mem_univ _,by simp [a],le_rfl⟩
    · exact ⟨true,mem_univ _,by simp [h],le_rfl⟩
  · rintro ⟨p,hp⟩
    simpa using hp {p} (by simp [shocks,mass])

variable (q : P → ℝ) (f : P → ℝ → ℝ)

theorem worst_limit (hc : ∀ p ∈ s, ContinuousOn (f p) (Set.Icc 0 (q p)))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun y => worst (eligible s q y) (fun p => f p y) S U w hk)
      (𝓝[>] x) (𝓝 (worst (beyond s q x) (fun p => f p x) S U w hk)) := by
  unfold worst
  apply Tendsto.finset_sup'_nhds_apply (f := fun F y =>
    price (live (eligible s q y) S (U ∪ F)) (fun p => f p y))
  intro F _
  have t := right_limit (live s S (U ∪ F)) q f (fun p hp => hc p (mem_filter.mp hp).1) hx
  unfold cost at t
  simpa only [after,eligible,beyond,live,filter_filter,and_comm] using t

theorem robust_jump (x : ℝ) :
    (b : WithTop ℝ) < worst (beyond s q x) c S U w hk ↔
      radius (cheap (beyond s q x) c b) S U w ≤ ↑k := by
  rw [← not_le,duality,not_lt]

end TST.V10.Frontier
