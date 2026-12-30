module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Phase
open Finset
open scoped Classical

/-! 8.12. A single initial word, then a clock but no new measurement. -/
variable {n T m : ℕ}

def first (x : Fin n) : Fin n :=
  ⟨if x.val = 0 then 0 else n-x.val, by split <;> omega⟩

theorem inverse (x : Fin n) : first (first x) = x := by
  apply Fin.ext
  simp only [first]
  split_ifs <;> omega

theorem hit (x : Fin n) (t : ℕ) :
    (x.val+t) % n = 0 ↔ t % n = (first x).val := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  have rem := Nat.mod_lt t hn
  rw [← Nat.add_mod_mod]
  simp only [first]
  by_cases le : x.val + t % n < n
  · rw [Nat.mod_eq_of_lt le]
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val + t % n),
    Nat.mod_eq_of_lt (by omega : x.val + t % n - n < n)]
  split <;> omega

def Valid (n T m : ℕ) :=
  ∃ (encode : Fin n → Fin m) (decode : Fin m → ℕ → Prop),
    ∀ (x : Fin n) t, t < T → (decode (encode x) t ↔ (x.val+t) % n = 0)

def summary (T : ℕ) (x : Fin n) : Fin (min (T+1) n) :=
  ⟨min (first x).val T,by have := (first x).isLt; omega⟩

theorem replay (n T : ℕ) : Valid n T (min (T+1) n) := by
  refine ⟨summary T, fun i t => t % n = i.val,fun x t ht => ?_⟩
  rw [hit]
  have := Nat.mod_le t n
  simp only [summary]
  omega

theorem distinguish (h : Valid n T m) : min (T+1) n ≤ m := by
  obtain ⟨enc,dec,ok⟩ := h
  let embed (i : Fin (min (T+1) n)) : Fin n := ⟨i.val,by omega⟩
  have separate (i j : Fin (min (T+1) n)) (lt : i < j)
      (eq : enc (first (embed i)) = enc (first (embed j))) : False := by
    have le : i.val < j.val := lt
    have hi : i.val < T := by omega
    have signal := (ok (first (embed i)) i.val hi).mpr
      ((hit _ _).mpr (by rw [inverse,Nat.mod_eq_of_lt (embed i).isLt]))
    rw [eq] at signal
    have e := (hit _ _).mp ((ok _ _ hi).mp signal)
    rw [inverse,Nat.mod_eq_of_lt (embed i).isLt] at e
    exact le.ne e
  have inj : Function.Injective (fun i => enc (first (embed i))) := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (separate i j lt eq).elim
    · exact same
    exact (separate j i gt eq.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem least_symbols (n T : ℕ) :
    IsLeast {m | Valid n T m} (min (T+1) n) :=
  ⟨replay n T,fun _ => distinguish⟩

theorem irreversible : Valid 6 3 4 ∧ ¬ Valid 6 4 4 := by
  exact ⟨replay 6 3,fun h => (by decide : ¬ min (4+1) 6 ≤ 4) (distinguish h)⟩

theorem refresh (n : ℕ) :
    ∃ read : Fin n → Bool, ∀ x : Fin n, ∀ t : ℕ,
      read ⟨(x.val+t)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩ = true ↔ (x.val+t)%n = 0 := by
  exact ⟨fun i : Fin n => decide (i.val = 0),by simp⟩

end TST.V10.Phase
