module

public import TST.V10.ReserveSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveInterface
open Finset
open scoped Classical


variable {I U : Type*} [Fintype I]
variable (c : U → ℝ)

def total (r : U → I → ℝ) (u : U) := c u + ∑ i, r u i

/-- All children share one setting u, then choose independently. -/
def assembled (K : U → I → Set ℝ) : Set ℝ :=
  {a | ∃ u, ∃ z : I → ℝ, (∀ i, z i ∈ K u i) ∧ c u + (∑ i, z i) = a}

/-- Equality of lower bounds entails equality of infima, even for an
    infinite family of parent settings whose optimum is not attained. -/
theorem compose (K : U → I → Set ℝ) (r : U → I → ℝ)
    (best : ∀ u i, IsLeast (K u i) (r u i)) :
    lowerBounds (assembled c K) = lowerBounds (Set.range (total c r)) := by
  ext a
  constructor
  · rintro h _ ⟨u,rfl⟩
    exact h ⟨u,r u,fun i => (best u i).1,rfl⟩
  rintro h _ ⟨u,z,hz,rfl⟩
  exact (h (Set.mem_range_self u)).trans
    (add_le_add le_rfl (sum_le_sum fun i _ => (best u i).2 (hz i)))

theorem attained (K : U → I → Set ℝ) (r : U → I → ℝ)
    (best : ∀ u i, IsLeast (K u i) (r u i)) {a : ℝ}
    (h : IsLeast (Set.range (total c r)) a) : IsLeast (assembled c K) a := by
  obtain ⟨u,e⟩ := h.1
  exact ⟨⟨u,r u,fun i => (best u i).1,e⟩,by rw [compose c K r best]; exact h.2⟩

theorem lowerMono {l r : U → I → ℝ} (le : ∀ u i, l u i ≤ r u i)
    {a b : ℝ} (ha : IsGLB (Set.range (total c l)) a)
    (hb : IsGLB (Set.range (total c r)) b) : a ≤ b := by
  apply hb.2
  rintro _ ⟨u,rfl⟩
  exact (ha.1 (Set.mem_range_self u)).trans
    (add_le_add le_rfl (sum_le_sum fun i _ => le u i))

theorem enclosure {l r h : U → I → ℝ} (e : I → ℝ)
    (lo : ∀ u i, l u i ≤ r u i) (hi : ∀ u i, r u i ≤ h u i)
    (gap : ∀ u i, h u i - l u i ≤ e i)
    {a b d : ℝ} (ha : IsGLB (Set.range (total c l)) a)
    (hb : IsGLB (Set.range (total c r)) b)
    (hd : IsGLB (Set.range (total c h)) d) :
    a ≤ b ∧ b ≤ d ∧ d - a ≤ ∑ i, e i := by
  refine ⟨lowerMono c lo ha hb,lowerMono c hi hb hd,?_⟩
  suffices d - (∑ i, e i) ≤ a by linarith
  apply ha.2
  rintro _ ⟨u,rfl⟩
  have g := sum_le_sum (s := univ) fun i _ => gap u i
  rw [sum_sub_distrib] at g
  have le : d ≤ total c h u := hd.1 (Set.mem_range_self u)
  unfold total at le ⊢
  linarith

theorem substitute {T : Type*} (r h : T → ℝ) :
    (∀ (P : Type) (c : P → ℝ) (test : P → T),
      Set.range (fun u => c u + r (test u)) = Set.range (fun u => c u + h (test u))) ↔
      r = h := by
  refine ⟨fun eq => ?_,by rintro rfl; simp⟩
  funext t
  have e := eq Unit (fun _ => 0) (fun _ => t)
  simpa using e

theorem sharedConflict :
    IsLeast (Set.range (fun s : Bool => if s then (1:ℝ) else 0)) 0 ∧
    IsLeast (Set.range (fun s : Bool => if s then (0:ℝ) else 1)) 0 ∧
    (if false then (0:ℝ) else 1) - (if false then (1:ℝ) else 0) = 1 := by
  refine ⟨⟨⟨false,rfl⟩,?_⟩,⟨⟨true,rfl⟩,?_⟩,by norm_num⟩
  all_goals rintro a ⟨s,rfl⟩; cases s <;> norm_num

theorem decision {a b d budget : ℝ} (l : a ≤ b) (h : b ≤ d) :
    (d ≤ budget → b ≤ budget) ∧ (budget < a → budget < b) :=
  ⟨fun e => h.trans e,fun e => e.trans_le l⟩

end TST.V10.ReserveInterface
