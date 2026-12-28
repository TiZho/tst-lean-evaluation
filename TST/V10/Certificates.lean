module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P Z A B : Type*}

/-- 5.1. Soundness and completeness for existence. -/
theorem incidence (R : Z → Set A) (F : P → Set Z) (π : P → Z → A)
    (sound : ∀ p z, z ∈ F p → π p z ∈ R z)
    (complete : ∀ z, (R z).Nonempty → ∃ p, z ∈ F p) :
    {z | (R z).Nonempty} = ⋃ p, F p := by
  ext z
  rw [Set.mem_iUnion]
  exact ⟨complete z, fun ⟨p,h⟩ => ⟨_,sound p z h⟩⟩

theorem policies (R : Z → Set A) (F : P → Set Z) (π : P → Z → A)
    (sound : ∀ p z, z ∈ F p → π p z ∈ R z)
    (full : ∀ z a, a ∈ R z → ∃ p, z ∈ F p ∧ π p z = a) (z : Z) :
    R z = (fun p => π p z) '' {p | z ∈ F p} := by
  ext a
  exact ⟨full z a, fun ⟨p,h,e⟩ => e ▸ sound p z h⟩

section
variable [PartialOrder B]

def upper (S : Set B) : Set B := {b | ∃ r ∈ S, r ≤ b}

theorem free_disposal (r : P → B) {b b' : B} (h : b ≤ b') :
    {p | r p ≤ b} ⊆ {p | r p ≤ b'} :=
  fun _ hp => le_trans hp h

theorem minimal_upper (S : Set B) (b : B) :
    Minimal (· ∈ upper S) b ↔ Minimal (· ∈ S) b := by
  constructor
  · rintro ⟨⟨r,hr,h⟩,hm⟩
    have e := le_antisymm h (hm ⟨r,hr,le_rfl⟩ h)
    exact ⟨e ▸ hr, fun x hx => hm ⟨x,hx,le_rfl⟩⟩
  · rintro ⟨hb,hm⟩
    refine ⟨⟨b,hb,le_rfl⟩,?_⟩
    rintro x ⟨r,hr,h⟩ hx
    exact (hm hr (h.trans hx)).trans h

/-- 5.2. The frontier generates the upper set and occurs in every generating family. -/
theorem frontier (S : Finset B) :
    upper (S : Set B) = upper {b | Minimal (· ∈ S) b} ∧
    ∀ T : Set B, upper T = upper (S : Set B) → {b | Minimal (· ∈ S) b} ⊆ T := by
  constructor
  · ext b
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨x,hx,m⟩ := S.exists_le_minimal hr
      exact ⟨x,m,hx.trans h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r,hr.1,h⟩
  · intro T he b hb
    have m := (minimal_upper (S : Set B) b).mpr hb
    rw [← he] at m
    exact ((minimal_upper T b).mp m).1
end

/-- Minimum over certificates, including the empty catalogue. -/
def price (s : Finset P) (c : P → ℝ) : WithTop ℝ := s.inf fun p => ↑(c p)

theorem price_le {s : Finset P} {c : P → ℝ} {b : ℝ} :
    price s c ≤ ↑b ↔ ∃ p ∈ s, c p ≤ b := by
  simp only [price, Finset.inf_le_iff (WithTop.coe_lt_top b), WithTop.coe_le_coe]

theorem price_top {s : Finset P} {c : P → ℝ} : price s c = ⊤ ↔ s = ∅ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
    exact (WithTop.coe_lt_top (c p)).not_ge (h ▸
      (price_le.mpr ⟨p,hp,le_rfl⟩ : price s c ≤ ↑(c p)))
  · rintro rfl
    simp [price]

theorem ext_budget {a b : WithTop ℝ} (h : ∀ x : ℝ, a ≤ ↑x ↔ b ≤ ↑x) : a = b := by
  apply le_antisymm
  · cases b with
    | top => exact le_top
    | coe x => exact (h x).mpr le_rfl
  · cases a with
    | top => exact le_top
    | coe x => exact (h x).mp le_rfl

theorem price_anti {s t : Finset P} (c : P → ℝ) (h : s ⊆ t) : price t c ≤ price s c :=
  Finset.le_inf_iff.mpr fun p hp => price_le.mpr ⟨p,h hp,le_rfl⟩

theorem same_price {s t : Finset P} {c : P → ℝ} (h : s ⊆ t) (ht : t.Nonempty) :
    price s c = price t c ↔ ∃ p ∈ s, price t c = ↑(c p) := by
  constructor
  · intro he
    have hs : s.Nonempty := by
      by_contra! e
      exact ht.ne_empty (price_top.mp (he.symm.trans (price_top.mpr e)))
    rw [← he]
    exact s.exists_mem_eq_inf hs _
  · rintro ⟨p,hp,e⟩
    refine le_antisymm ?_ (price_anti c h)
    rw [e]
    exact price_le.mpr ⟨p,hp,le_rfl⟩

end TST.V10.Frontier
