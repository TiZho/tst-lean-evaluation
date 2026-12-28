module

public import TST.V10.CostLimits
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

open Filter Topology
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- A real budget determines even the extended value, including the empty minimum. -/
def minimumSpec (A : Set P) (f : P → ℝ) (v : WithTop ℝ) :=
  ∀ b : ℝ, v ≤ ↑b ↔ ∃ p ∈ A, f p ≤ b

theorem compact_minimum {A : Set P} {f : P → ℝ} (ha : IsClosed A) (hf : ContinuousOn f A) :
    ∃ v, minimumSpec A f v := by
  by_cases ne : A.Nonempty
  · obtain ⟨p,hp,e⟩ := ha.isCompact.exists_isMinOn ne hf
    exact ⟨↑(f p),fun b => ⟨fun h => ⟨p,hp,WithTop.coe_le_coe.mp h⟩,
      fun ⟨i,hi,h⟩ => WithTop.coe_le_coe.mpr ((isMinOn_iff.mp e i hi).trans h)⟩⟩
  · exact ⟨⊤,fun b => iff_of_false (WithTop.coe_lt_top b).not_ge
      (fun ⟨p,hp,_⟩ => ne ⟨p,hp⟩)⟩

/-- 5.4, compact extension. No monotonicity of the costs is needed. -/
theorem compact_limit (q : P → ℝ) (f : P × ℝ → ℝ) (hq : Continuous q)
    (hf : ContinuousOn f {z | 0 ≤ z.2 ∧ z.2 ≤ q z.1}) {x : ℝ} (hx : 0 ≤ x) :
    ∃ (C : ℝ → WithTop ℝ) (v : WithTop ℝ),
      (∀ y, 0 ≤ y → minimumSpec {p | y ≤ q p} (fun p => f (p,y)) (C y)) ∧
      minimumSpec (closure {p | x < q p}) (fun p => f (p,x)) v ∧
      Tendsto C (𝓝[>] x) (𝓝 v) := by
  let A := {p | x < q p}
  have closed (y : ℝ) : IsClosed {p | y ≤ q p} := isClosed_le continuous_const hq
  have sub : closure A ⊆ {p | x ≤ q p} := closure_minimal (fun i h => (show x < q i from h).le) (closed x)
  have cont (y : ℝ) (hy : 0 ≤ y) : ContinuousOn (fun p => f (p,y)) {p | y ≤ q p} :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨hy,h⟩)
  have existsC (y : ℝ) :
      ∃ v, 0 ≤ y → minimumSpec {p | y ≤ q p} (fun p => f (p,y)) v := by
    by_cases h : 0 ≤ y
    · obtain ⟨v,hv⟩ := compact_minimum (closed y) (cont y h)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨⊤,fun hy => (h hy).elim⟩
  choose C hC using existsC
  obtain ⟨v,hv⟩ := compact_minimum isClosed_closure ((cont x hx).mono sub)
  refine ⟨C,v,hC,hv,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    cases a with
    | top => exact (not_lt_of_ge le_top ha).elim
    | coe b =>
      let T := {z : P × ℝ | z.1 ∈ closure A ∧ (0 ≤ z.2 ∧ z.2 ≤ q z.1)}
      have ct : IsClosed T := (isClosed_closure.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hq.comp continuous_fst)))
      have cp := isClosedMap_snd_of_compactSpace _
        (ct.isClosed_le (hf.mono (fun _ h => h.2)) (continuousOn_const (c := b)))
      have out : x ∈ (Prod.snd '' {z ∈ T | f z ≤ b})ᶜ := by
        rintro ⟨⟨p,y⟩,⟨h,hb⟩,e⟩
        change y = x at e
        subst y
        exact ha.not_ge ((hv b).mpr ⟨p,h.1,hb⟩)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (cp.isOpen_compl.mem_nhds out)] with y hy hn
      have hy0 := hx.trans (le_of_lt (show x < y from hy))
      apply lt_of_not_ge
      intro le
      obtain ⟨p,hp,hb⟩ := (hC y hy0 b).mp le
      exact hn ⟨(p,y),⟨⟨subset_closure (lt_of_lt_of_le hy hp),hy0,hp⟩,hb⟩,rfl⟩
  · intro a ha
    obtain ⟨u,hvu,hua⟩ := exists_between ha
    cases u with
    | top => exact (not_lt_of_ge le_top hua).elim
    | coe b =>
      obtain ⟨p,hp,le⟩ := (hv b).mp hvu.le
      have lt : (f (p,x) : WithTop ℝ) < a := (WithTop.coe_le_coe.mpr le).trans_lt hua
      have near : ContinuousWithinAt (fun i => f (i,x)) A p :=
        (cont x hx p (sub hp)).mono (fun i h => (show x < q i from h).le)
      have : (𝓝[A] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
      obtain ⟨i,hi,hlt⟩ := ((eventually_mem_nhdsWithin (a := p) (s := A)).and
        ((WithTop.continuous_coe.continuousAt.tendsto.comp near).eventually
          (gt_mem_nhds lt))).exists
      have hi' : x < q i := hi
      have ci : ContinuousOn (fun y => f (i,y)) (Set.Icc 0 (q i)) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
      have t : ContinuousWithinAt (fun y => f (i,y)) (Set.Ioi x) x := by
        apply (ci x ⟨hx,hi'.le⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hi')] with y hy hq'
        exact ⟨hx.trans (le_of_lt hy),hq'⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hi'),
        (WithTop.continuous_coe.continuousAt.tendsto.comp t).eventually
          (gt_mem_nhds (show (f (i,x) : WithTop ℝ) < a from hlt))] with y hy hq' hy'
      exact lt_of_le_of_lt ((hC y (hx.trans (le_of_lt hy)) _).mpr ⟨i,hq',le_rfl⟩) hy'

end TST.V10.Frontier
