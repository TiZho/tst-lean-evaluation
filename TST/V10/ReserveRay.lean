module

public import TST.V10.ShockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P E J : Type*}

def deficit (r b e : ℝ) : WithTop ℝ :=
  if 0 < e then ↑(max 0 ((r-b)/e)) else if r ≤ b then ↑(0:ℝ) else ⊤

theorem deficit_le {r b e t : ℝ} (he : 0 ≤ e) :
    deficit r b e ≤ ↑t ↔ 0 ≤ t ∧ r ≤ b + t * e := by
  rcases he.eq_or_lt with h|h
  · subst e
    by_cases h : r ≤ b <;> simp [deficit,h]
  · rw [deficit,ite_eq_left h,WithTop.coe_le_coe,max_le_iff,div_le_iff₀ h]
    constructor <;> rintro ⟨a,d⟩ <;> exact ⟨a,by linarith⟩

variable [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J]
  (s : Finset P) (S : P → Finset E) (U : Finset E) (w : E → ℝ)
  {k : ℝ} (hk : 0 ≤ k) (r : P → J → ℝ) (b e : J → ℝ)

def reserve := (shocks U w k).sup' (shocks_ne U w hk) fun F =>
  (live s S (U ∪ F)).inf fun p =>
    univ.sup' univ_nonempty fun j => deficit (r p j) (b j) (e j)

/-- The same intensity must work for all shocks. Each shock can select a different plan. -/
theorem reserve_le (he : ∀ j, 0 ≤ e j) (t : ℝ) :
    reserve s S U w hk r b e ≤ ↑t ↔
      0 ≤ t ∧ ∀ F ∈ shocks U w k, ∃ p ∈ live s S (U ∪ F), ∀ j, r p j ≤ b j + t * e j := by
  simp only [reserve,sup'_le_iff,Finset.inf_le_iff (WithTop.coe_lt_top t),mem_univ,true_implies]
  constructor
  · intro h
    obtain ⟨F,hF⟩ := shocks_ne U w hk
    obtain ⟨p,_,hp⟩ := h F hF
    obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨((deficit_le (he j)).mp (hp j)).1,?_⟩
    intro G hG
    obtain ⟨i,hi,ok⟩ := h G hG
    exact ⟨i,hi,fun l => ((deficit_le (he l)).mp (ok l)).2⟩
  · rintro ⟨ht,h⟩ F hf
    obtain ⟨p,hp,a⟩ := h F hf
    exact ⟨p,hp,fun j => (deficit_le (he j)).mpr ⟨ht,a j⟩⟩

theorem attained_reserve (he : ∀ j, 0 ≤ e j) {v : ℝ}
    (h : reserve s S U w hk r b e = ↑v) :
    IsLeast {t : ℝ | 0 ≤ t ∧ ∀ F ∈ shocks U w k, ∃ p ∈ live s S (U ∪ F),
      ∀ j, r p j ≤ b j + t * e j} v := by
  refine ⟨(reserve_le s S U w hk r b e he v).mp h.le,?_⟩
  intro t ht
  exact WithTop.coe_le_coe.mp (h.ge.trans ((reserve_le s S U w hk r b e he t).mpr ht))

/-- Mapping over WithTop preserves total failure. -/
theorem scalar_reserve (c : P → ℝ) (a : ℝ) :
    reserve s S U w hk (fun p (_ : Unit) => c p) (fun _ => a) (fun _ => 1) =
      (worst s c S U w hk).map (fun v => max 0 (v-a)) := by
  apply ext_budget
  intro t
  rw [reserve_le _ _ _ _ _ _ _ _ (by intro; norm_num)]
  have eq : (∀ F ∈ shocks U w k, ∃ p ∈ live s S (U ∪ F), c p ≤ a+t) ↔
      worst s c S U w hk ≤ ↑(a+t) := by
    simp only [worst,sup'_le_iff,price_le]
  simp only [mul_one,forall_const,eq]
  cases worst s c S U w hk with
  | top => simp
  | coe x =>
    simp only [WithTop.map_coe,WithTop.coe_le_coe,max_le_iff]
    constructor <;> rintro ⟨a',h⟩ <;> exact ⟨a',by linarith⟩

end TST.V10.Frontier
