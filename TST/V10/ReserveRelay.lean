module

public import TST.V10.ReserveFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveRelay
open Finset
open scoped Classical


open ReserveFan

def triangle (b : ℝ) : Set ℝ :=
  {a | ∃ x y z u : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧
    z ∈ Set.Icc (0 : ℝ) 1 ∧ u ∈ Set.Icc (0 : ℝ) b ∧
    1+b ≤ x+y+u ∧ 1 ≤ x+z ∧ 1 ≤ y+z ∧ x+y+z+u = a}

def upstream (b : ℝ) := max ((3+b)/2) (1+b)

theorem triangle_min {b : ℝ} (hb : 0 ≤ b) :
    IsLeast (triangle b) (upstream b) := by
  constructor
  · rcases le_total b 1 with h|h
    · refine ⟨(1+b)/2,(1+b)/2,(1-b)/2,0,?_⟩
      unfold upstream
      rw [max_eq_left (by linarith)]
      simp only [Set.mem_Icc]
      repeat' first | constructor | linarith
    refine ⟨1,1,0,b-1,?_⟩
    unfold upstream
    rw [max_eq_right (by linarith)]
    simp only [Set.mem_Icc]
    repeat' first | constructor | linarith
  rintro a ⟨x,y,z,u,_,_,hz,hu,l,m,n,rfl⟩
  exact max_le (by linarith [hu.1]) (by linarith [hz.1])

/-- Increasing the budget changes the failure boundary but leaves the kink fixed. -/
theorem transition {a : ℝ} (ha : 2 < a) :
    upstream 1 < a ∧ (∀ b, upstream b ≤ a ↔ b ≤ a-1) ∧
    (∀ h : ℝ, 0 < h → upstream 1 - upstream (1-h) = h/2 ∧
      upstream (1+h) - upstream 1 = h) := by
  unfold upstream
  refine ⟨?_,fun b => ?_,fun h hh => ?_⟩ <;> grind

def transmission (x : ℝ) := upstream x - 3/2
def downstream (n x : ℝ) := 1/4 + (n-1)*max 0 (x-5/4)

theorem signal {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (3/2)) :
    transmission x ∈ Set.Icc (0 : ℝ) 1 ∧
    max 0 (transmission x - 3/4) = max 0 (x-5/4) ∧ upstream x < 3 := by
  unfold transmission upstream
  simp only [Set.mem_Icc] at *
  grind

/-- All conclusions refer to the same revealed alternatives and late window. -/
theorem relay {E : Type*} [Fintype E] (o : E) (s : Finset E) (hs : s.Nonempty)
    {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (3/2)) :
    IsLeast (triangle x) (upstream x) ∧ upstream x < 3 ∧
    (∀ i ∈ s, IsLeast (dedicated o {i} (transmission x) (3/4)) (1/4)) ∧
    IsLeast (dedicated o s (transmission x) (3/4)) (downstream s.card x) := by
  obtain ⟨ht,e,l⟩ := signal h
  refine ⟨triangle_min h.1,l,fun i _ => ?_,?_⟩
  · have eq : price (({i} : Finset E).card : ℝ) (transmission x) (3/4) = 1/4 := by
      norm_num [price]
    rw [← eq]
    exact onePlan o _ (singleton_nonempty _) ht.1 ht.2 (by norm_num) (by norm_num)
  have eq : price s.card (transmission x) (3/4) = downstream s.card x := by
    unfold price downstream
    rw [e]
    ring
  rw [← eq]
  exact onePlan o s hs ht.1 ht.2 (by norm_num) (by norm_num)

theorem boundary {n : ℝ} (hn : 1 < n) (x : ℝ) :
    downstream n x ≤ 3/8 ↔ x ≤ 5/4+1/(8*(n-1)) := by
  have pos : 0 < 8*(n-1) := by linarith
  unfold downstream
  rw [add_comm (5/4) (1/(8*(n-1))),← sub_le_iff_le_add,le_div_iff₀ pos]
  rcases le_total x (5/4) with h|h
  · rw [max_eq_left (by linarith)]
    constructor <;> intro <;> nlinarith
  rw [max_eq_right (by linarith)]
  constructor <;> intro <;> linarith

theorem onset (n : ℝ) :
    upstream (5/4) < 3 ∧ downstream n (5/4) < 3/8 ∧
    ∀ h : ℝ, 0 < h → downstream n (5/4-h) = downstream n (5/4) ∧
      downstream n (5/4+h) - downstream n (5/4) = (n-1)*h := by
  refine ⟨by norm_num [upstream],by norm_num [downstream],fun h hh => ?_⟩
  unfold downstream
  rw [max_eq_left (by linarith : 5/4-h-5/4 ≤ (0:ℝ)),sub_self,max_self,
      max_eq_right (by linarith : (0:ℝ) ≤ 5/4+h-5/4)]
  constructor <;> ring

theorem three :
    (∀ x, downstream 3 x ≤ 3/8 ↔ x ≤ 21/16) ∧
    downstream 3 (11/8) = 1/2 ∧ downstream 2 (11/8) = 3/8 ∧
    price (3/2) (7/8) (3/4) = 5/16 ∧ price 3 (7/8) (19/24) = 3/8 := by
  refine ⟨fun x => ?_,?_⟩
  · rw [boundary (by norm_num : (1:ℝ)<3)]
    norm_num
  norm_num [downstream,price]

end TST.V10.ReserveRelay
