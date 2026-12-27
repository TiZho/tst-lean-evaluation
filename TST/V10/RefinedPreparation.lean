module

public import TST.V10.Preparation

@[expose] public section
noncomputable section
namespace TST.V10.Preparation
open Finset Capacity Diagnostic

variable {J X Y U K C D : Type*} [Fintype J] [DecidableEq X] [DecidableEq Y]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    {L : J → X} {M : J → Y} {π : Y → X} {service : J → U → ℝ}

/-- Equation (3), work. Copy a minimizing announcement of each parent
to its children. The fine cut may omit some of the parent's tasks. -/
theorem work_projection (cont : ∀ j, Continuous (service j)) (stock : J → ℝ)
    (proj : L = π ∘ M) (E : Finset Y) :
    demand (need M stock service) E ≤ demand (need L stock service) (E.image π) := by
  subst L
  choose u hu using fun x => (need_attained cont (π ∘ M) stock x).1
  have le : demand (need M stock service) E ≤
      demand (fun y => work M stock service y ((u ∘ π) y)) E :=
    sum_le_sum fun y _ => (need_attained cont M stock y).2 ⟨(u ∘ π) y, rfl⟩
  apply le.trans
  rw [← show (fun x => work (π ∘ M) stock service x (u x)) =
    need (π ∘ M) stock service from funext hu, demand_work, demand_work]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem π (mem_filter.mp hj).2⟩
  · exact fun _ _ _ => le_max_right _ _

variable [Fintype K] [DecidableEq C] [DecidableEq D]
    {P : K → X → C} {Q : K → Y → D} {h : K → ℝ}

omit [DecidableEq Y] in
/-- Equation (3), time. The old observation can be read from the new one. -/
theorem duration_projection (hh : ∀ k, 0 < h k)
    (ref : Refines Q (fun k => P k ∘ π)) (E : Finset Y) :
    duration P h (E.image π) ≤ duration Q h E := by
  simpa only [duration, image_image] using duration_mono hh ref E

variable [Nonempty K] [Fintype X] [Fintype Y]

/-- Note 03, theorem 2. Equality at a positive baseline occurs exactly when
some nonempty fine cut projects to an old maximizer without losing work
or gaining duration. The monotonicity statement also covers baseline zero. -/
theorem refined_rate (cont : ∀ j, Continuous (service j)) (stock : J → ℝ)
    (hh : ∀ k, 0 < h k) (proj : L = π ∘ M)
    (ref : Refines Q (fun k => P k ∘ π)) :
    let g := need L stock service
    let f := need M stock service
    let r := rate P h g
    rate Q h f ≤ r ∧ (0 < r → (rate Q h f = r ↔
      ∃ E : Finset Y, E.Nonempty ∧
        demand g (E.image π) / duration P h (E.image π) = r ∧
        demand f E = demand g (E.image π) ∧
        duration Q h E = duration P h (E.image π))) := by
  intro g f r
  have nn : 0 ≤ r := rate_nonneg _ _ _
  have bound (E : Finset Y) : demand g (E.image π) ≤ r * duration P h (E.image π) :=
    (rate_le hh nn).mp (show rate P h g ≤ r from le_rfl) _
  have work (E : Finset Y) : demand f E ≤ demand g (E.image π) :=
    work_projection cont stock proj E
  have time := duration_projection hh ref
  have mono : rate Q h f ≤ r := (rate_le hh nn).mpr fun E =>
    (work E).trans ((bound E).trans (mul_le_mul_of_nonneg_left (time E) nn))
  refine ⟨mono, fun pos => ⟨?_, ?_⟩⟩
  · intro equal
    obtain ⟨E, _, att⟩ := exists_mem_eq_sup' univ_nonempty
      (fun E => demand f E / duration Q h E)
    have tight : demand f E / duration Q h E = r := att.symm.trans equal
    have ne : E.Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty] at tight
      exact pos.ne (by simpa [demand] using tight)
    have eq := (div_eq_iff (duration_pos hh ne).ne').mp tight
    have same : duration Q h E = duration P h (E.image π) := by
      apply le_antisymm _ (time E)
      exact le_of_mul_le_mul_left (eq.ge.trans ((work E).trans (bound E))) pos
    rw [same] at eq
    have unchanged := le_antisymm (work E) ((bound E).trans_eq eq.symm)
    exact ⟨E, ne, (div_eq_iff (duration_pos hh (ne.image π)).ne').mpr
      (unchanged.symm.trans eq), unchanged, same⟩
  · rintro ⟨E, _, active, same, timeEq⟩
    have le := ratio_le_rate Q h f E
    rw [same, timeEq, active] at le
    exact le_antisymm mono le

end TST.V10.Preparation
