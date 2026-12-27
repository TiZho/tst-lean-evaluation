module

public import TST.V10.Loop
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.Messages
open Finset

variable {J : Type*} {l r : J → ℝ} {S : Finset J}

/-- Each message selects one common point for the scenarios sending it. -/
def Hits (l r : J → ℝ) (S : Finset J) (M : Finset ℝ) :=
  ∀ i ∈ S, ∃ x ∈ M, l i ≤ x ∧ x ≤ r i

def Separated (l r : J → ℝ) (P : Finset J) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → r i < l j ∨ r j < l i

theorem packing_bound {P : Finset J} {M : Finset ℝ}
    (sub : P ⊆ S) (sep : Separated l r P) (hit : Hits l r S M) :
    P.card ≤ M.card := by
  classical
  have pick (i : J) : ∃ x : ℝ, i ∈ S → x ∈ M ∧ l i ≤ x ∧ x ≤ r i := by
    by_cases h : i ∈ S
    · obtain ⟨x, hx⟩ := hit i h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose x hx using pick
  apply card_le_card_of_injOn x (fun i hi => (hx i (sub hi)).1)
  intro i hi j hj eq
  by_contra diff
  obtain ⟨_, a, b⟩ := hx i (sub hi)
  obtain ⟨_, c, d⟩ := hx j (sub hj)
  rcases sep i hi j hj diff with h | h <;> linarith

/-- Select the earliest right endpoint and remove all intervals containing it.
The chosen intervals are a simultaneous lower-bound certificate. -/
theorem greedy (valid : ∀ i ∈ S, l i ≤ r i) :
    ∃ (M : Finset ℝ) (P : Finset J), Hits l r S M ∧ P ⊆ S ∧
      Separated l r P ∧ M.card ≤ P.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i, hi, first⟩ := S.exists_min_image r ne
      let T := S.filter fun j => r i < l j
      have sub : T ⊆ S := filter_subset _ _
      have out : i ∉ T := fun h => (valid i hi).not_gt (mem_filter.mp h).2
      obtain ⟨M, P, hit, inside, sep, size⟩ :=
        ih T ⟨sub, fun rev => out (rev hi)⟩ (fun j hj => valid j (sub hj))
      refine ⟨insert (r i) M, insert i P, ?_, insert_subset hi (inside.trans sub), ?_, ?_⟩
      · intro j hj
        rcases le_or_gt (l j) (r i) with le | lt
        · exact ⟨r i, mem_insert_self _ _, le, first j hj⟩
        · obtain ⟨x, hx, ok⟩ := hit j (mem_filter.mpr ⟨hj, lt⟩)
          exact ⟨x, mem_insert_of_mem hx, ok⟩
      · intro j hj k hk diff
        rcases mem_insert.mp hj with ej | jP <;> rcases mem_insert.mp hk with ek | kP
        · exact (diff (ej.trans ek.symm)).elim
        · rw [ej]; exact Or.inl (mem_filter.mp (inside kP)).2
        · rw [ek]; exact Or.inr (mem_filter.mp (inside jP)).2
        · exact sep j jP k kP diff
      · rw [card_insert_of_notMem (fun h => out (inside h))]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right size 1)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅, ∅, by simp [Hits], by simp, by simp [Separated], le_rfl⟩

/-- Note 03, theorem 4, including the fixed-length binary budget. -/
theorem minimum_messages (valid : ∀ i ∈ S, l i ≤ r i) :
    ∃ m : ℕ, IsLeast {k | ∃ M, Hits l r S M ∧ M.card = k} m ∧
      IsGreatest {k | ∃ P, P ⊆ S ∧ Separated l r P ∧ P.card = k} m ∧
      ∀ n : ℕ, (∃ M, Hits l r S M ∧ M.card ≤ 2^n) ↔ Nat.clog 2 m ≤ n := by
  obtain ⟨M, P, hit, sub, sep, size⟩ := greedy valid
  have eq := le_antisymm size (packing_bound sub sep hit)
  refine ⟨P.card, ⟨⟨M, hit, eq⟩, ?_⟩, ⟨⟨P, sub, sep, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨N, ok, rfl⟩
    exact packing_bound sub sep ok
  · rintro _ ⟨Q, hQ, ok, rfl⟩
    exact (packing_bound hQ ok hit).trans size
  · intro n
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact ⟨fun ⟨_, ok, le⟩ => (packing_bound sub sep ok).trans le,
      fun le => ⟨M, hit, size.trans le⟩⟩

/-- For a nonempty cell with attained component maxima, the interval
criterion is equivalent to feasibility of its envelope. -/
theorem cell_iff {p q : J → ℝ} {P Q A B h k : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hh : 0 < h) (hk : 0 < k)
    (hp : 0 < P) (hq : 0 < Q)
    (ep : IsGreatest (p '' (S : Set J)) P) (eq : IsGreatest (q '' (S : Set J)) Q) :
    Network.feasible ![P,Q] (TwoSites.cross h k) ![A,B] 1 ↔
      ∃ x, ∀ i ∈ S, Real.sqrt (k*p i) ≤ x ∧ x ≤ Real.sqrt (A*B) - Real.sqrt (h*q i) := by
  rw [TwoSites.loop_iff ha hb hh hk hp hq]
  constructor
  · intro le
    have root := Real.le_sqrt_of_sq_le le
    refine ⟨Real.sqrt (k*P), fun i hi => ⟨Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (ep.2 ⟨i, hi, rfl⟩) hk.le), ?_⟩⟩
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (eq.2 ⟨i, hi, rfl⟩) hh.le))).trans root)
  · rintro ⟨x, ok⟩
    obtain ⟨i, hi, rfl⟩ := ep.1
    obtain ⟨j, hj, rfl⟩ := eq.1
    have le := le_sub_iff_add_le.mp ((ok i hi).1.trans (ok j hj).2)
    exact (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) le 2).trans_eq
      (Real.sq_sqrt (mul_pos ha hb).le)

end TST.V10.Messages
