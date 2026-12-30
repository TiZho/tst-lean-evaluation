module

public import TST.V10.ProfileLoss
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.DecisionCodes
open Finset
open scoped Classical

/-! 8.11. The encoder observes the world. The decoder only receives its
message. A size budget need not be fully used. -/
variable {X P : Type*} [Nonempty P]

def Code (ok : X → P → Prop) (n : ℕ) :=
  ∃ (enc : X → Fin n) (dec : Fin n → P), ∀ x, ok x (dec (enc x))

def Cover (ok : X → P → Prop) (n : ℕ) :=
  ∃ D : Finset P, D.card ≤ n ∧ ∀ x, ∃ a ∈ D, ok x a

theorem code_iff (ok : X → P → Prop) (n : ℕ) : Code ok n ↔ Cover ok n := by
  constructor
  · rintro ⟨enc,dec,h⟩
    exact ⟨univ.image dec,card_image_le.trans (by simp),fun x =>
      ⟨_,mem_image_of_mem dec (mem_univ (enc x)),h x⟩⟩
  rintro ⟨D,size,all⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥D) (β := Fin n)
    (by simpa using size)
  choose a ha using all
  let e (x : X) : D := ⟨a x,(ha x).1⟩
  let dec := Function.extend f (fun d : D => d.val) (fun _ => Classical.arbitrary P)
  refine ⟨fun x => f (e x),dec,fun x => ?_⟩
  dsimp [dec]
  rw [Function.Injective.extend_apply f.injective]
  exact (ha x).2

open Profiles
variable [Fintype P]
def qualified (r : X → P → ℕ) (k ε : ℕ) (x : X) (a : P) :=
  k < r x a ∧ high (r x) ≤ r x a + ε

theorem monotone (r : X → P → ℕ) {k l ε δ m n : ℕ}
    (service : l ≤ k) (lossBudget : ε ≤ δ) (size : m ≤ n)
    (h : Code (qualified r k ε) m) : Code (qualified r l δ) n := by
  obtain ⟨D,hd,hD⟩ := (code_iff _ _).mp h
  apply (code_iff _ _).mpr
  refine ⟨D,hd.trans size,fun x => ?_⟩
  obtain ⟨a,ha,le,b⟩ := hD x
  exact ⟨a,ha,service.trans_lt le,b.trans (Nat.add_le_add_left lossBudget _)⟩

/-- The reduction itself, with no complexity-class axiom. -/
theorem incidence (E : X → P → Prop) (n : ℕ) :
    Code (qualified (fun x a => if E x a then 1 else 0) 0 0) n ↔ Cover E n := by
  have eq : qualified (fun x a => if E x a then 1 else 0) 0 0 = E := by
    funext x a
    apply propext
    have le : high (fun i => if E x i then 1 else 0) ≤ 1 :=
      high_le _ (by intro i; split <;> omega)
    by_cases h : E x a
    · simp [qualified,h,le]
    simp [qualified,h]
  rw [eq,code_iff]

variable [Fintype X] [Nonempty X]

/-- Every fully informed table is compared with the single decoded table,
using precisely the directed loss of Note 07. -/
theorem service_loss (r : X → P → ℕ) (k ε : ℕ) (a : X → P) :
    (∀ x, qualified r k ε x (a x)) ↔
      (∀ x, k < r x (a x)) ∧
        loss (fun (f : X → P) x => r x (f x)) (fun (_ : Unit) x => r x (a x)) ≤ ε := by
  rw [loss_le]
  constructor
  · intro h
    exact ⟨fun x => (h x).1,fun f => ⟨(),fun x =>
      (le_high (r x) (f x)).trans (h x).2⟩⟩
  rintro ⟨safe,all⟩ x
  refine ⟨safe x,high_le _ fun i => ?_⟩
  obtain ⟨_,le⟩ := all (fun _ => i)
  exact le x

end TST.V10.DecisionCodes
