module

public import TST.V10.ProcessorExample
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Processor
open Finset
open scoped Classical

open Filter Topology

/-- A failed job cannot witness a danger. The reduced set of required dangers
is the same as in ProcessorExample, with the far danger included only above 0.1. -/
def tolerates (m R : ℝ) :=
  ∀ F : Finset ℕ, F.card ≤ 1 →
    if m ≤ 1/10 then
      Program work (fun j (_ : Unit) => j ∉ F ∧ covers j true) (fun _ => budget m true) R
    else Program work (fun j i => j ∉ F ∧ covers j i) (budget m) R

def protectedRate (m : ℝ) :=
  if m ≤ 1/10 then 5/(9/10-m) else max (5/(9/10-m)) (10/(3/2-m))

theorem protected_iff {m R : ℝ} (hr : 0 ≤ R) (hm : m < 9/10) :
    tolerates m R ↔ protectedRate m ≤ R := by
  have fail (F : Finset ℕ) (h : F.card ≤ 1) (b : 2 ∈ F) : 0 ∉ F ∧ 1 ∉ F := by
    have e := card_le_one.mp h
    exact ⟨fun a => (by decide : (0:ℕ) ≠ 2) (e _ a _ b),fun a => (by decide : (1:ℕ) ≠ 2) (e _ a _ b)⟩
  have atNear (φ : Bool → ℕ) :
      due φ (budget m) (budget m true) = {φ true} := by
    ext j
    rw [due_iff]
    simp [Bool.exists_bool,budget,eq_comm,show ¬ (3:ℝ)/2-m ≤ 9/10-m by linarith]
  have atFar (φ : Bool → ℕ) :
      due φ (budget m) (budget m false) = {φ false,φ true} := by
    ext j
    rw [due_iff]
    simp [Bool.exists_bool,budget,show (9:ℝ)/10-m ≤ 3/2-m by linarith,eq_comm]
  unfold tolerates protectedRate
  by_cases h : m ≤ 1/10
  · simp only [ite_eq_left h,serial_iff hr work_pos,div_le_iff₀ (sub_pos.mpr hm)]
    have due1 (φ : Unit → ℕ) :
        due φ (fun _ => budget m true) (budget m true) = {φ ()} := by
      ext j
      simp only [due_iff,mem_singleton,le_refl,true_and]
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
    constructor
    · intro ok
      obtain ⟨φ,hit,b⟩ := ok {0} (by simp)
      have e : φ () = 2 := (hit ()).2.resolve_right (by simpa using (hit ()).1)
      specialize b ()
      rw [due1] at b
      simpa [e,work,budget] using b
    · intro enough F hf
      by_cases b : 2 ∈ F
      · refine ⟨fun _ => 0,fun _ => ⟨(fail F hf b).1,Or.inr rfl⟩,fun _ => ?_⟩
        rw [due1]
        norm_num [work,budget]
        linarith
      · refine ⟨fun _ => 2,fun _ => ⟨b,Or.inl rfl⟩,fun _ => ?_⟩
        rw [due1]
        simpa [work,budget] using enough
  · simp only [ite_eq_right h,serial_iff hr work_pos,max_le_iff,
      div_le_iff₀ (sub_pos.mpr hm),div_le_iff₀ (show 0 < 3/2-m by linarith)]
    constructor
    · intro ok
      obtain ⟨φ,hit,b⟩ := ok {0} (by simp)
      obtain ⟨ψ,serve,a⟩ := ok {2} (by simp)
      have e : φ true = 2 := (hit true).2.resolve_right (by simpa using (hit true).1)
      have u : ψ true = 0 := (serve true).2.resolve_left (by simpa using (serve true).1)
      have v : ψ false = 1 := (serve false).2.resolve_left (by simpa using (serve false).1)
      specialize b true
      specialize a false
      rw [atNear] at b
      rw [atFar] at a
      constructor
      · simpa [e,work,budget] using b
      · norm_num [u,v,work,budget,sum_insert] at a
        exact a
    · rintro ⟨near,far⟩ F hf
      by_cases b : 2 ∈ F
      · refine ⟨fun i => if i then 0 else 1,?_,?_⟩
        · rintro (_|_) <;> simp [covers,(fail F hf b).1,(fail F hf b).2]
        · rintro (_|_)
          · rw [atFar]
            norm_num [work,budget,sum_insert]
            exact far
          · rw [atNear]
            norm_num [work,budget]
            linarith
      · refine ⟨fun _ => 2,fun _ => ⟨b,Or.inl rfl⟩,?_⟩
        rintro (_|_)
        · rw [atFar]
          norm_num [work,budget]
          linarith
        · rw [atNear]
          simpa [work,budget] using near

theorem protected_jump :
    IsLeast {R | 0 ≤ R ∧ tolerates (1/10) R} (25/4) ∧
    Tendsto protectedRate (𝓝[>] (1/10)) (𝓝 (50/7)) ∧
    (50/7 : ℝ)/(25/4)-1 = 1/7 := by
  have eq : protectedRate (1/10) = 25/4 := by norm_num [protectedRate]
  refine ⟨⟨⟨by norm_num,(protected_iff (by norm_num) (by norm_num)).mpr eq.le⟩,
    fun _ h => eq.ge.trans ((protected_iff h.1 (by norm_num)).mp h.2)⟩,?_,by norm_num⟩
  have quot (z d : ℝ) (hd : 1/10 < d) :
      ContinuousAt (fun m => z/(d-m)) (1/10) :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hd).ne'
  have cont : ContinuousAt (fun m : ℝ => max (5/(9/10-m)) (10/(3/2-m))) (1/10) :=
    (quot 5 (9/10) (by norm_num)).sup (quot 10 (3/2) (by norm_num))
  have val : max (5/(9/10-1/10) : ℝ) (10/(3/2-1/10)) = 50/7 := by norm_num [max_def]
  rw [← val]
  apply (cont.continuousWithinAt (s := Set.Ioi (1/10))).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (ite_eq_right (not_le.mpr (show 1/10 < y from hy))).symm

end TST.V10.Processor
