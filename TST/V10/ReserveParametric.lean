module

public import TST.V10.CollectivePrice
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Projection
open Finset
open scoped Classical


variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def demand (h : I → ℝ) (G : I → K → ℝ) (b : K → ℝ) (i : I) := h i + dot (G i) b

def envelope (h : I → ℝ) (G : I → K → ℝ) {V : Finset (I → ℝ)}
    (ne : V.Nonempty) (b : K → ℝ) := V.sup' ne (fun q => dot q (demand h G b))

variable (h : I → ℝ) (G : I → K → ℝ) {V : Finset (I → ℝ)} (ne : V.Nonempty)

theorem continuous_price : Continuous (envelope h G ne) := by
  unfold envelope dot demand
  apply Continuous.finset_sup'_apply
  intro i _
  unfold dot
  fun_prop

theorem affine_row (q : I → ℝ) (x y : K → ℝ) (a b : ℝ) (e : a+b = 1) :
    dot q (demand h G (a • x + b • y)) =
    a*dot q (demand h G x)+b*dot q (demand h G y) := by
  unfold dot
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have row : dot (G i) (a • x + b • y) = a*dot (G i) x+b*dot (G i) y := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum,
      mul_left_comm a,mul_left_comm b]
  unfold demand
  rw [row]
  linear_combination -(q i*h i) * e

theorem convex_price : ConvexOn ℝ Set.univ (envelope h G ne) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  apply sup'_le
  intro q m
  rw [affine_row h G q x y a b e]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_sup' (fun r => dot r (demand h G x)) m) ha)
    (mul_le_mul_of_nonneg_left (le_sup' (fun r => dot r (demand h G y)) m) hb)

theorem monotone_price (pos : 0 ≤ G) (nn : ∀ q ∈ V, 0 ≤ q) :
    Monotone (envelope h G ne) := by
  intro x y le
  apply sup'_le
  intro q m
  refine le_trans ?_ (le_sup' (fun r => dot r (demand h G y)) m)
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (le k) (pos i k))) (nn q m i)

theorem parametric (A : J → I → ℝ) (p : J → ℝ) (hp : 0 ≤ p) :
    ∃ (U V : Finset (I → ℝ)) (ne : V.Nonempty), (∀ q ∈ V, cert A p q) ∧
      Continuous (envelope h G ne) ∧ ConvexOn ℝ Set.univ (envelope h G ne) ∧
      (0 ≤ G → Monotone (envelope h G ne)) ∧
      ∀ b a, plan A p (demand h G b) a ↔
        (∀ u ∈ U, dot u (demand h G b) ≤ 0) ∧ envelope h G ne b ≤ a := by
  obtain ⟨U,V,e,_,hv,f⟩ := catalogue A p hp
  refine ⟨U,V,e,hv,continuous_price h G e,convex_price h G e,
    fun pos => monotone_price h G e pos (fun q m => (hv q m).1),?_⟩
  intro b a
  rw [f,envelope,sup'_le_iff]

end TST.V10.Projection
