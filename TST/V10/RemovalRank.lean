module

public import TST.V10.ShockCost
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P : Type*} [DecidableEq P] (s : Finset P) (c : P → ℝ) (k : ℕ)

def removals := s.powerset.filter fun L => L.card ≤ k

omit [DecidableEq P] in
theorem removals_ne : (removals s k).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩

def ranked := (removals s k).sup' (removals_ne s k) fun L => price (s \ L) c

theorem rank_le (b : ℝ) : ranked s c k ≤ ↑b ↔ k < (cheap s c b).card := by
  rw [ranked,sup'_le_iff]
  constructor
  · intro h
    by_contra! hle
    obtain ⟨p,hp,hb⟩ := price_le.mp
      (h (cheap s c b) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hle⟩))
    obtain ⟨a,n⟩ := mem_sdiff.mp hp
    exact n (mem_filter.mpr ⟨a,hb⟩)
  · intro h L hL
    have le := (mem_filter.mp hL).2
    have ns : ¬ cheap s c b ⊆ L := fun sub => h.not_ge ((card_le_card sub).trans le)
    obtain ⟨p,hp,out⟩ := not_subset.mp ns
    obtain ⟨a,t⟩ := mem_filter.mp hp
    exact price_le.mpr ⟨p,mem_sdiff.mpr ⟨a,out⟩,t⟩

theorem exhausted (h : s.card ≤ k) : ranked s c k = ⊤ := by
  apply ext_budget
  intro b
  rw [rank_le]
  exact iff_of_false (not_lt.mpr ((card_le_card (filter_subset _ _)).trans h))
    (WithTop.coe_lt_top b).not_ge

theorem loss_mono {t : Finset P} (sub : t ⊆ s) : ranked s c k ≤ ranked t c k := by
  generalize he : ranked t c k = a
  cases a with
  | top => exact le_top
  | coe x =>
    apply (rank_le s c k x).mpr
    exact ((rank_le t c k x).mp he.le).trans_le (card_le_card (filter_subset_filter _ sub))

/-- The order statistic counts tied certificates separately. Indices start at zero. -/
theorem rank_sorted {n : ℕ} (a : Fin n → ℝ) (h : Monotone a) (i : Fin n) :
    ranked univ a i.val = ↑(a i) := by
  apply ext_budget
  intro b
  rw [rank_le,WithTop.coe_le_coe]
  constructor
  · intro bound
    by_contra! lt
    have sub : cheap univ a b ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      exact lt_of_not_ge fun le => lt.not_ge ((h le).trans (mem_filter.mp hj).2)
    exact bound.not_ge ((card_le_card sub).trans_eq (Fin.card_Iio i))
  · intro hb
    have sub : Iic i ⊆ cheap univ a b :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,(h (mem_Iic.mp hj)).trans hb⟩
    exact (show i.val < (Iic i).card by rw [Fin.card_Iic]; exact Nat.lt_succ_self _).trans_le
      (card_le_card sub)

section
variable {F : Type*} (D : Finset F) (ok : P → F → Prop)

def covers (J : Finset P) := J ⊆ s ∧ ∀ f ∈ D, ∃ p ∈ J, ok p f

/-- Each message determines one certificate, shared across its whole cell. -/
def code (n : ℕ) := ∃ dec : Fin n → Option P, ∀ f ∈ D,
  ∃ i p, dec i = some p ∧ p ∈ s ∧ ok p f

theorem code_iff (n : ℕ) : code s D ok n ↔ ∃ J, covers s D ok J ∧ J.card ≤ n := by
  constructor
  · rintro ⟨dec,h⟩
    let J := s.filter (fun p => ∃ i, dec i = some p)
    refine ⟨J,⟨filter_subset _ _,?_⟩,?_⟩
    · intro f hf
      obtain ⟨i,p,e,a,b⟩ := h f hf
      exact ⟨p,mem_filter.mpr ⟨a,i,e⟩,b⟩
    · have sub : J.image some ⊆ univ.image dec := by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
        obtain ⟨i,e⟩ := (mem_filter.mp hp).2
        exact mem_image.mpr ⟨i,mem_univ _,e⟩
      have le := (card_le_card sub).trans card_image_le
      rwa [card_image_of_injective _ (Option.some_injective P),card_univ,Fintype.card_fin] at le
  · rintro ⟨J,⟨sub,hit⟩,le⟩
    let enc : J ↪ Fin n := Function.Embedding.nonempty_of_card_le
      (by simpa using le : Fintype.card J ≤ Fintype.card (Fin n)) |>.some
    refine ⟨Function.extend enc (fun p => some p.val) (fun _ => none),?_⟩
    intro f hf
    obtain ⟨p,hp,h⟩ := hit f hf
    exact ⟨enc ⟨p,hp⟩,p,enc.injective.extend_apply _ _ _,sub hp,h⟩

theorem bits (h : ∀ f ∈ D, ∃ p ∈ s, ok p f) :
    ∃ m : ℕ, IsLeast {k | ∃ J, covers s D ok J ∧ J.card = k} m ∧
      ∀ n : ℕ, code s D ok (2^n) ↔ Nat.clog 2 m ≤ n := by
  let T := s.powerset.filter (covers s D ok)
  have ht : T.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Subset.rfl,h⟩⟩
  obtain ⟨J,hj,minimal⟩ := T.exists_min_image card ht
  have good := (mem_filter.mp hj).2
  have least (K) (hk : covers s D ok K) := minimal K (mem_filter.mpr ⟨mem_powerset.mpr hk.1,hk⟩)
  refine ⟨J.card,⟨⟨J,good,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨K,hk,rfl⟩
    exact least K hk
  · intro n
    rw [code_iff,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact ⟨fun ⟨K,hk,le⟩ => (least K hk).trans le,fun le => ⟨J,good,le⟩⟩
end

end TST.V10.Frontier
