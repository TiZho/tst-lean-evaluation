module

public import TST.V10.Certificates
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

variable {P Q H : Type*}

theorem attained_price {s : Finset P} {c : P → ℝ} {a : ℝ} (e : price s c = ↑a) :
    ∃ p ∈ s, c p = a := by
  obtain ⟨i,hi,_⟩ := price_le.mp e.le
  obtain ⟨p,hp,h⟩ := s.exists_mem_eq_inf ⟨i,hi⟩ (fun p => (c p : WithTop ℝ))
  exact ⟨p,hp,WithTop.coe_eq_coe.mp (h.symm.trans e)⟩

def table (s : Finset P) (c : P → ℝ) (l : P → H) (h : H) :=
  price (s.filter fun p => l p = h) c

variable (s : Finset P) (t : Finset Q) (c : P → ℝ) (d : Q → ℝ) (l : P → H) (r : Q → H)

def compatible := (s ×ˢ t).filter fun z => l z.1 = r z.2
def parent := price (compatible s t l r) (fun z => c z.1 + d z.2)

theorem parent_le (b : ℝ) : parent s t c d l r ≤ ↑b ↔
    ∃ p ∈ s, ∃ q ∈ t, l p = r q ∧ c p + d q ≤ b := by
  simp only [parent,price_le,compatible,Prod.exists,mem_filter,mem_product]
  exact ⟨fun ⟨p,q,⟨⟨hp,hq⟩,e⟩,a⟩ => ⟨p,hp,q,hq,e,a⟩,
    fun ⟨p,hp,q,hq,e,a⟩ => ⟨p,q,⟨⟨hp,hq⟩,e⟩,a⟩⟩

theorem common_label : parent s t c d l r ≠ ⊤ ↔
    ∃ h, (∃ p ∈ s, l p = h) ∧ (∃ q ∈ t, r q = h) := by
  rw [parent,ne_eq,price_top,← ne_eq,← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨p,q⟩,h⟩
    obtain ⟨a,e⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp a
    exact ⟨r q,⟨p,hp,e⟩,q,hq,rfl⟩
  · rintro ⟨h,⟨p,hp,e⟩,q,hq,f⟩
    exact ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,e.trans f.symm⟩⟩

/-- Labels absent on the left always contribute infinity, so its image suffices. -/
theorem composition :
    parent s t c d l r = (s.image l).inf (fun h => table s c l h + table t d r h) := by
  apply ext_budget
  intro b
  rw [parent_le,Finset.inf_le_iff (WithTop.coe_lt_top b)]
  constructor
  · rintro ⟨p,hp,q,hq,e,a⟩
    have u : table s c l (l p) ≤ ↑(c p) := price_le.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,le_rfl⟩
    have v : table t d r (l p) ≤ ↑(d q) := price_le.mpr ⟨q,mem_filter.mpr ⟨hq,e.symm⟩,le_rfl⟩
    exact ⟨l p,mem_image_of_mem l hp,(add_le_add u v).trans (WithTop.coe_le_coe.mpr a)⟩
  · rintro ⟨h,_,le⟩
    unfold table at le
    generalize ha : price (s.filter (fun p => l p = h)) c = a at le
    generalize hb : price (t.filter (fun q => r q = h)) d = v at le
    cases a with
    | top => simp at le
    | coe x =>
      cases v with
      | top => simp at le
      | coe y =>
        obtain ⟨p,hp,ep⟩ := attained_price ha
        obtain ⟨q,hq,eq⟩ := attained_price hb
        obtain ⟨sp,a⟩ := mem_filter.mp hp
        obtain ⟨tq,b'⟩ := mem_filter.mp hq
        exact ⟨p,sp,q,tq,a.trans b'.symm,by rw [ep,eq]; exact WithTop.coe_le_coe.mp le⟩

theorem no_premium {x y : ℝ} (hs : price s c = ↑x) (ht : price t d = ↑y) :
    parent s t c d l r = ↑(x+y) ↔
    ∃ p ∈ s, ∃ q ∈ t, l p = r q ∧ c p = x ∧ d q = y := by
  have a (p) (hp : p ∈ s) : x ≤ c p :=
    WithTop.coe_le_coe.mp (hs.ge.trans (price_le.mpr ⟨p,hp,le_rfl⟩))
  have b (q) (hq : q ∈ t) : y ≤ d q :=
    WithTop.coe_le_coe.mp (ht.ge.trans (price_le.mpr ⟨q,hq,le_rfl⟩))
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,e,m⟩ := (parent_le s t c d l r _).mp h.le
    exact ⟨p,hp,q,hq,e,by linarith [a p hp,b q hq],by linarith [a p hp,b q hq]⟩
  · rintro ⟨p,hp,q,hq,e,u,v⟩
    refine le_antisymm ((parent_le s t c d l r _).mpr ⟨p,hp,q,hq,e,by rw [u,v]⟩) ?_
    apply Finset.le_inf_iff.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp h).1
    exact WithTop.coe_le_coe.mpr (add_le_add (a i hi) (b j hj))

end TST.V10.Frontier
