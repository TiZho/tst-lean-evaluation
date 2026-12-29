module

public import TST.V10.CommonPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

open Frontier
variable {W P Y : Type*} (B : Y → Finset W) (d : W → ℝ) (ok : W → P → Prop)

def blocked (K : Finset W) := ¬ ∃ p, ∀ w ∈ K, ok w p
def cuts (s : Finset W) := s.powerset.filter fun K => Minimal (blocked ok) K

def height (K : Finset W) : ℝ :=
  if h : K.Nonempty then K.sup' h d else 0

theorem minimal_inside {s : Finset W} (bad : blocked ok s) :
    ∃ K ∈ cuts ok s, K ⊆ s := by
  let T := s.powerset.filter (blocked ok)
  obtain ⟨K,hK,m⟩ := T.exists_le_minimal (a:=s) (mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩)
  refine ⟨K,mem_filter.mpr ⟨mem_powerset.mpr hK,(mem_filter.mp m.1).2,?_⟩,hK⟩
  intro L hL sub
  exact m.2 (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans sub hK),hL⟩) sub

variable [Fintype Y]

def cutThreshold : WithTop ℝ := univ.inf fun y => price (cuts ok (B y)) (height d)

theorem cut_failure [Nonempty P] (k : ℝ) :
    cutThreshold B d ok ≤ ↑k ↔ ¬ Wins (restrict B d k) ok := by
  simp only [cutThreshold,Finset.inf_le_iff (WithTop.coe_lt_top k),mem_univ,true_and,
    price_le,common_iff,not_forall]
  constructor
  · rintro ⟨y,K,hK,le⟩
    obtain ⟨sub,m⟩ := mem_filter.mp hK
    have ne : K.Nonempty := by
      by_contra hn
      exact m.1 ⟨Classical.arbitrary P,fun w hw => (hn ⟨w,hw⟩).elim⟩
    rw [height,dite_eq_left ne,sup'_le_iff] at le
    refine ⟨y,?_⟩
    rintro ⟨p,hp⟩
    exact m.1 ⟨p,fun w hw => hp w (mem_filter.mpr ⟨mem_powerset.mp sub hw,le w hw⟩)⟩
  · rintro ⟨y,h⟩
    obtain ⟨K,hK,sub⟩ := minimal_inside ok (s:=restrict B d k y) h
    have m := (mem_filter.mp hK).2
    have ne : K.Nonempty := by
      by_contra hn
      exact m.1 ⟨Classical.arbitrary P,fun w hw => (hn ⟨w,hw⟩).elim⟩
    refine ⟨y,K,mem_filter.mpr ⟨mem_powerset.mpr
      (sub.trans (filter_subset _ _)),m⟩,?_⟩
    rw [height,dite_eq_left ne,sup'_le_iff]
    exact fun w hw => (mem_filter.mp (sub hw)).2

variable [Fintype P] [Nonempty P]

def margin : WithTop ℝ := univ.inf fun y =>
  univ.sup' univ_nonempty fun p => price ((B y).filter fun w => ¬ ok w p) d

theorem margin_iff (k : ℝ) :
    (k : WithTop ℝ) < margin B d ok ↔ Wins (restrict B d k) ok := by
  rw [common_iff]
  simp only [margin,Finset.lt_inf_iff (WithTop.coe_lt_top k),lt_sup'_iff,mem_univ,
    true_implies,true_and,price,WithTop.coe_lt_coe,
    restrict,mem_filter,and_imp]
  exact forall_congr' fun _ => exists_congr fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => by
      rw [← not_le]
      tauto

theorem obstruction_identity : margin B d ok = cutThreshold B d ok := by
  apply ext_budget
  intro k
  rw [cut_failure,← margin_iff,not_lt]

omit [Fintype Y] [Nonempty P] in
theorem obstruction_size {K : Finset W} (h : Minimal (blocked ok) K) :
    K.card ≤ Fintype.card P := by
  have inv (p : P) : ∃ w ∈ K, ¬ ok w p := by
    by_contra! good
    exact h.1 ⟨p,good⟩
  choose f hf using inv
  have sub : univ.image f ⊆ K := by
    intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact (hf p).1
  have rev : K ⊆ univ.image f := by
    apply h.2 _ sub
    rintro ⟨p,hp⟩
    exact (hf p).2 (hp (f p) (mem_image_of_mem f (mem_univ _)))
  exact (card_le_card rev).trans (card_image_le.trans (card_univ.le))

end TST.V10.Trust
