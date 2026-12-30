module

public import TST.V10.ProfileJoin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Catalogue
open Finset
open scoped Classical

/-! Page 16. The finite cost at precision ε, with infeasibility represented by top. -/
variable {M N : Type*}

structure Models (M : Type*) where
  valid : M → Prop
  cost : M → ℝ
  error : M → ℕ

namespace Models
variable (C : Models M) (e : ℕ)

def accepts (m : M) := C.valid m ∧ C.error m ≤ e

variable [Fintype M]

def price : WithTop ℝ :=
  if h : (univ.filter (C.accepts e)).Nonempty then
    ↑((univ.filter (C.accepts e)).inf' h C.cost)
  else ⊤

theorem price_le (m : M) (ok : C.accepts e m) : C.price e ≤ C.cost m := by
  have hm := mem_filter.mpr ⟨mem_univ m,ok⟩
  rw [price,dite_eq_left (show (univ.filter (C.accepts e)).Nonempty from ⟨m,hm⟩)]
  exact WithTop.coe_le_coe.mpr (inf'_le _ hm)

theorem attains (h : C.price e ≠ ⊤) :
    ∃ m, C.accepts e m ∧ C.price e = C.cost m := by
  unfold price at *
  split at h
  · rename_i ne
    obtain ⟨m,hm,eq⟩ := exists_mem_eq_inf' ne C.cost
    exact ⟨m,(mem_filter.mp hm).2,by rw [dite_eq_left ne,eq]⟩
  exact (h rfl).elim

theorem simulate [Fintype N] (D : Models N) (d : ℕ)
    (step : ∀ m, C.accepts e m → ∃ n, D.accepts d n ∧ D.cost n ≤ C.cost m) :
    D.price d ≤ C.price e := by
  by_cases h : C.price e = ⊤
  · rw [h]; exact le_top
  obtain ⟨m,hm,eq⟩ := C.attains e h
  obtain ⟨n,hn,le⟩ := step m hm
  rw [eq]
  exact (D.price_le d n hn).trans (WithTop.coe_le_coe.mpr le)

theorem antitone : Antitone (fun i => C.price i) :=
  fun i j le => C.simulate i C j fun m h => ⟨m,⟨h.1,h.2.trans le⟩,le_rfl⟩

theorem plateau {d : ℕ} (le : e ≤ d)
    (gap : ∀ m, C.valid m → C.error m ≤ d → C.error m ≤ e) :
    C.price e = C.price d := by
  exact le_antisymm (C.simulate d C e fun m h => ⟨m,⟨h.1,gap m h.1 h.2⟩,le_rfl⟩)
    (C.antitone le)

end Models

open Profiles
variable {I J A B X Y S R : Type*}
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
  [Fintype M] [Fintype N]

/-- Page 18. The admissibility premise includes compatibility of the two
witnesses. The error bound is derived from 7.6, not assumed. -/
theorem compose (C : Models M) (D : Models N) (E : Models (M × N))
    (L : ℕ) (u : S → R → X) (v : S → R → Y)
    (ref : I → X → ℕ) (other : J → Y → ℕ)
    (left : M → A → X → ℕ) (right : N → B → Y → ℕ)
    (hc : ∀ m, C.error m = loss ref (left m))
    (hd : ∀ n, D.error n = loss other (right n))
    (he : ∀ m n, E.error (m,n) =
      loss (join L u v ref other) (join L u v (left m) (right n)))
    (link : ∀ m n, C.valid m → D.valid n →
      E.valid (m,n) ∧ E.cost (m,n) ≤ C.cost m + D.cost n) (e d : ℕ) :
    E.price (e+d) ≤ C.price e + D.price d := by
  by_cases c : C.price e = ⊤
  · simp [c]
  by_cases f : D.price d = ⊤
  · simp [f]
  obtain ⟨m,⟨hm,em⟩,eq⟩ := C.attains _ c
  obtain ⟨n,⟨hn,en⟩,eq'⟩ := D.attains _ f
  obtain ⟨good,cost⟩ := link m n hm hn
  rw [eq,eq',← WithTop.coe_add]
  refine (E.price_le _ (m,n) ⟨good,?_⟩).trans (WithTop.coe_le_coe.mpr cost)
  rw [he]
  rw [hc] at em
  rw [hd] at en
  exact (join_bound L u v ref other (left m) (right n)).trans
    ((min_le_right _ _).trans (Nat.add_le_add em en))

end TST.V10.Catalogue
