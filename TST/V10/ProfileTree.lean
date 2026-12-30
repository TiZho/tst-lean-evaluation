module

public import TST.V10.ProfileJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

/-! Inductive certificate for an arbitrary hierarchy. The first table keeps
all internal variables, the second is the reduced interface. -/

variable {I J X T : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype X] [Nonempty X] [Fintype T] [Nonempty T]

def direct (a : I → X → T → ℕ) (i : I) (x : X) := low (a i x)

def Exact (a : I → X → T → ℕ) (b : J → X → ℕ) :=
  frontier (direct a) = frontier b

omit [Fintype I] [Nonempty I] [Fintype X] [Nonempty X] in
theorem leaf (a : I → X → T → ℕ) : Exact a (direct a) := rfl

omit [Fintype I] [Nonempty I] in
/-- Each deletion must have a witness among the rules still retained. -/
theorem prune {K : Type*} [Fintype K] [Nonempty K]
    {a : I → X → T → ℕ} {b : J → X → ℕ} (h : Exact a b)
    (keep : K → J) (covers : ∀ j, ∃ k, b j ≤ b (keep k)) :
    Exact a (b ∘ keep) := by
  apply Eq.trans h
  exact (frontier_iff ..).mpr ⟨(loss_zero ..).mpr covers,
    (loss_zero ..).mpr (fun k => ⟨keep k,le_rfl⟩)⟩

omit [Nonempty I] [Fintype J] [Nonempty J] [Fintype X] [Nonempty X] in
theorem maximal_witness (a : I → X → ℕ) (i : I) :
    ∃ j, frontier a (a j) ∧ a i ≤ a j := by
  obtain ⟨f,hf,le⟩ := dominating a i
  obtain ⟨j,rfl⟩ := hf.1
  exact ⟨j,hf,le⟩

variable {K M Y U S R : Type*}
  [Fintype K] [Nonempty K] [Fintype M] [Nonempty M]
  [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U]
  [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
  (L : ℕ) (u : S → R → X) (v : S → R → Y)

def flatPair (a : I → X → T → ℕ) (b : K → Y → U → ℕ)
    (p : I × K) (s : S) (w : R × T × U) :=
  min L (a p.1 (u s w.1) w.2.1 + b p.2 (v s w.1) w.2.2)

theorem exact_node {a : I → X → T → ℕ} {b : K → Y → U → ℕ}
    {c : J → X → ℕ} {d : M → Y → ℕ} (left : Exact a c) (right : Exact b d) :
    Exact (flatPair L u v a b) (join L u v c d) := by
  have eq : direct (flatPair L u v a b) = join L u v (direct a) (direct b) := by
    funext p s
    unfold direct join
    rw [← flatten (fun r (t : T × U) => flatPair L u v a b p s (r,t))]
    apply congrArg low
    funext r
    exact (flat_node L (a p.1 (u s r)) (b p.2 (v s r))).symm
  unfold Exact
  rw [eq]
  exact prune_join L u v _ _ _ _ left right

omit [Fintype I] [Nonempty I] in
theorem regroup {K : Type*} [Fintype K] [Nonempty K]
    {a : I → X → T → ℕ} {b : J → X → ℕ} {c : K → X → ℕ}
    (left : Exact a b) (right : Exact a c) (test : X → ℕ) :
    value L b test = value L c test := by
  obtain ⟨h,k⟩ := (frontier_iff b c).mp (Eq.trans (Eq.symm left) right)
  exact le_antisymm (transfer L b c test 0 h.le) (transfer L c b test 0 k.le)

end TST.V10.Profiles
