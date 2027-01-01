module

public import TST.V10.ReserveProjection
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Projection
open Finset
open scoped Classical


variable {I J : Type*} [Fintype I] [Fintype J]
variable (A : J → I → ℝ) (p : J → ℝ)

def plan (b : I → ℝ) (a : ℝ) :=
  ∃ x : J → ℝ, 0 ≤ x ∧ (∀ i, b i ≤ ∑ j, x j*A j i) ∧ dot x p ≤ a

def cert (q : I → ℝ) := 0 ≤ q ∧ ∀ j, dot q (A j) ≤ p j

def ext (b : I → ℝ) (a : ℝ) : Option I → ℝ
  | none => -a
  | some i => b i

omit [Fintype J] in
theorem splitRow (w : Option I → ℝ) (b : I → ℝ) (a : ℝ) :
    dot w (ext b a) = dot (fun i => w (some i)) b - w none * a := by
  unfold dot
  rw [Fintype.sum_option]
  simp only [ext,mul_neg,sub_eq_neg_add]

omit [Fintype I] in
theorem augment (b : I → ℝ) (a : ℝ) :
    plan A p b a ↔ feasible (fun j => ext (A j) (p j)) univ (ext b a) := by
  unfold plan feasible
  refine exists_congr fun x => and_congr_right fun _ => ?_
  simp only [Option.forall,ext,mul_neg,sum_neg_distrib,neg_le_neg_iff,dot,and_comm]

def normRow (w : Option I → ℝ) (i : I) := w (some i) / w none

omit [Fintype J] in
theorem normDot (w : Option I → ℝ) (b : I → ℝ) :
    dot (normRow w) b = dot (fun i => w (some i)) b / w none := by
  simp only [dot,normRow,div_eq_mul_inv,mul_right_comm _ (w none)⁻¹,sum_mul]

/-- A fixed finite catalogue, uniform in every right-hand side and budget.
    Rows with zero budget weight constrain feasibility even at unlimited budget. -/
theorem catalogue (hp : 0 ≤ p) :
    ∃ U V : Finset (I → ℝ), V.Nonempty ∧
      (∀ u ∈ U, cert A 0 u) ∧ (∀ q ∈ V, cert A p q) ∧
      ∀ b a, plan A p b a ↔ (∀ u ∈ U, dot u b ≤ 0) ∧ (∀ q ∈ V, dot q b ≤ a) := by
  obtain ⟨W,hw,e⟩ := projection (fun j => ext (A j) (p j)) univ
  let U := (W.filter (fun w => w none = 0)).image (fun w i => w (some i))
  let V := insert (0 : I → ℝ) ((W.filter (fun w => 0 < w none)).image normRow)
  have col (w) (m : w ∈ W) (j : J) : dot (fun i => w (some i)) (A j) ≤ w none * p j :=
    sub_nonpos.mp (by rw [← splitRow]; exact (hw w m).2 j (mem_univ _))
  refine ⟨U,V,insert_nonempty _ _,?_,?_,?_⟩
  · intro u hu
    obtain ⟨w,m,rfl⟩ := mem_image.mp hu
    obtain ⟨m,z⟩ := mem_filter.mp m
    exact ⟨fun i => (hw w m).1 _,fun j => by simpa [z] using col w m j⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨le_rfl,fun j => by simpa [dot] using hp j⟩
    obtain ⟨w,m,rfl⟩ := mem_image.mp hq
    obtain ⟨m,pos⟩ := mem_filter.mp m
    refine ⟨fun i => div_nonneg ((hw w m).1 _) pos.le,fun j => ?_⟩
    rw [normDot,div_le_iff₀ pos,mul_comm (p j)]
    exact col w m j
  intro b a
  constructor
  · intro h
    have le := (e _).mp ((augment A p b a).mp h)
    constructor
    · intro u hu
      obtain ⟨w,m,rfl⟩ := mem_image.mp hu
      obtain ⟨m,z⟩ := mem_filter.mp m
      simpa [splitRow,z] using le w m
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · obtain ⟨x,hx,_,l⟩ := h
      simpa [dot] using (show 0 ≤ a from le_trans
        (show 0 ≤ dot x p from sum_nonneg fun j _ => mul_nonneg (hx j) (hp j)) l)
    obtain ⟨w,m,rfl⟩ := mem_image.mp hq
    obtain ⟨m,pos⟩ := mem_filter.mp m
    rw [normDot,div_le_iff₀ pos,mul_comm a]
    exact sub_nonpos.mp (by rw [← splitRow]; exact le w m)
  rintro ⟨hu,hv⟩
  rw [augment,e]
  intro w m
  rw [splitRow,sub_nonpos]
  rcases (show 0 ≤ w none from (hw w m).1 _).eq_or_lt with z|pos
  · rw [← z,zero_mul]
    exact hu _ (mem_image_of_mem _ (mem_filter.mpr ⟨m,z.symm⟩))
  have l := hv (normRow w) (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨m,pos⟩)))
  rwa [normDot,div_le_iff₀ pos,mul_comm a] at l

theorem weak {b q : I → ℝ} {a : ℝ} (h : plan A p b a) (hq : cert A p q) :
    dot q b ≤ a := by
  obtain ⟨x,hx,hb,ha⟩ := h
  have l := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hb i) (hq.1 i)
  simp only [mul_sum] at l
  rw [sum_comm (f := fun i j => q i * (x j * A j i))] at l
  refine l.trans (le_trans (sum_le_sum ?_) ha)
  intro j _
  simpa only [dot,mul_sum,mul_left_comm (x j)] using mul_le_mul_of_nonneg_left (hq.2 j) (hx j)

theorem strong (hp : 0 ≤ p) (b : I → ℝ) (ok : ∃ a, plan A p b a) :
    ∃ q, cert A p q ∧ IsLeast {a | plan A p b a} (dot q b) := by
  obtain ⟨U,V,ne,_,hv,e⟩ := catalogue A p hp
  obtain ⟨q,m,h⟩ := exists_max_image V (fun q => dot q b) ne
  obtain ⟨a,ha⟩ := ok
  exact ⟨q,hv q m,(e _ _).mpr ⟨((e _ _).mp ha).1,h⟩,fun _ l => weak A p l (hv q m)⟩

end TST.V10.Projection
