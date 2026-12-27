module

public import TST.V10.Preparation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.Compensation
open Finset Capacity

variable {X I : Type*} [DecidableEq X] [Fintype I]

/-- Install t units of a fixed portfolio e, whose resources have access sets p. -/
def reinforced (b e : I → ℝ) (t : ℝ) (i : I) := b i + t * e i

theorem cut_reinforced (p : I → Finset X) (b e : I → ℝ) (t : ℝ) (A : Finset X) :
    cut p (reinforced b e t) A = cut p b A + t * cut p e A := by
  unfold cut cutOn
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold contribution reinforced
  split <;> simp

/-- All cuts that the reinforcement cannot reach already fit. -/
def Reachable (p : I → Finset X) (b e : I → ℝ) (g : X → ℝ) : Prop :=
  ∀ A, cut p e A = 0 → demand g A ≤ cut p b A

variable [Fintype X]

/-- Zero denominators contribute zero in ℝ. Reachable is therefore essential. -/
def minimum (p : I → Finset X) (b e : I → ℝ) (g : X → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun A => max 0 ((demand g A - cut p b A) / cut p e A)

variable {p : I → Finset X} {b e : I → ℝ} {g : X → ℝ} {t : ℝ}

theorem minimum_nonneg (p : I → Finset X) (b e : I → ℝ) (g : X → ℝ) :
    0 ≤ minimum p b e g :=
  (le_max_left _ _).trans (le_sup' (fun A => max 0 ((demand g A - cut p b A) / cut p e A))
    (mem_univ ∅))

/-- Exact substitution test on a finite resource graph, including unreachable cuts. -/
theorem feasible_iff_minimum (hb : 0 ≤ b) (he : 0 ≤ e) (hg : 0 ≤ g) (ht : 0 ≤ t) :
    g ∈ feasible p (reinforced b e t) ↔ Reachable p b e g ∧ minimum p b e g ≤ t := by
  have nn : 0 ≤ reinforced b e t := fun i => add_nonneg (hb i) (mul_nonneg ht (he i))
  rw [feasible_iff nn hg]
  simp only [cut_reinforced, minimum, sup'_le_iff, mem_univ, forall_const, max_le_iff,
    and_iff_right ht]
  constructor
  · intro h
    refine ⟨fun A z => by simpa [z] using h A, fun A => ?_⟩
    rcases (show 0 ≤ cut p e A from cut_nonneg he p univ A).eq_or_lt with z | pos
    · simpa [← z] using ht
    · exact (div_le_iff₀ pos).mpr (by linarith [h A])
  · rintro ⟨reach, bounds⟩ A
    rcases (show 0 ≤ cut p e A from cut_nonneg he p univ A).eq_or_lt with z | pos
    · simpa [← z] using reach A z.symm
    · linarith [(div_le_iff₀ pos).mp (bounds A)]

theorem least_reinforcement (hb : 0 ≤ b) (he : 0 ≤ e) (hg : 0 ≤ g)
    (reach : Reachable p b e g) :
    IsLeast {t | 0 ≤ t ∧ g ∈ feasible p (reinforced b e t)} (minimum p b e g) := by
  have nn := minimum_nonneg p b e g
  exact ⟨⟨nn, (feasible_iff_minimum hb he hg nn).mpr ⟨reach, le_rfl⟩⟩,
    fun _ ok => ((feasible_iff_minimum hb he hg ok.1).mp ok.2).2⟩

/-- A deficient cut with no access to the portfolio is a complete
certificate of impossibility, not merely a sufficient obstruction. -/
theorem impossible_iff (hb : 0 ≤ b) (he : 0 ≤ e) (hg : 0 ≤ g) :
    (¬ ∃ t, 0 ≤ t ∧ g ∈ feasible p (reinforced b e t)) ↔
      ∃ A, cut p e A = 0 ∧ cut p b A < demand g A := by
  constructor
  · intro impossible
    have no : ¬ Reachable p b e g :=
      fun ok => impossible ⟨_, (least_reinforcement hb he hg ok).1⟩
    unfold Reachable at no
    push Not at no
    exact no
  · rintro ⟨A, z, low⟩ ⟨t, ht, ok⟩
    exact low.not_ge (((feasible_iff_minimum hb he hg ht).mp ok).1 A z)

open Preparation

variable {J U : Type*} [Fintype J] [DecidableEq J]

/-- Every dedicated task inherits the access rights of its final cell. -/
def ports (L : J → X) (p : I → Finset X) (i : I) := univ.filter fun j => L j ∈ p i

omit [Fintype X] in
theorem ports_cut (L : J → X) (p : I → Finset X) (b : I → ℝ) (A : Finset J) :
    cut (ports L p) b A = cut p b (A.image L) := by
  apply sum_congr rfl
  intro i _
  have meets : (A ∩ ports L p i).Nonempty ↔ (A.image L ∩ p i).Nonempty := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨inside, port⟩ := mem_inter.mp hj
      exact ⟨L j, mem_inter.mpr ⟨mem_image_of_mem L inside, (mem_filter.mp port).2⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨inside, port⟩ := mem_inter.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp inside
      exact ⟨j, mem_inter.mpr ⟨hj, mem_filter.mpr ⟨mem_univ _, port⟩⟩⟩
  simp only [contribution, meets]

/-- Choose one common announcement per leaf and route the actual task
deficits. Unlike a uniform rate, each resource now has its own budget. -/
def Restores (L : J → X) (p : I → Finset X) (b : I → ℝ) (stock : J → ℝ)
    (service : J → U → ℝ) : Prop :=
  ∃ u : X → U, (fun j => max (stock j - service j (u (L j))) 0) ∈ feasible (ports L p) b

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    {L : J → X} {stock : J → ℝ} {service : J → U → ℝ}

theorem restores_iff (cont : ∀ j, Continuous (service j)) (hb : 0 ≤ b) :
    Restores L p b stock service ↔ need L stock service ∈ feasible p b := by
  rw [feasible_iff hb (need_nonneg cont _ _)]
  constructor
  · rintro ⟨u, ok⟩ A
    let B := univ.filter fun j => L j ∈ A
    have le : demand (need L stock service) A ≤
        demand (fun x => work L stock service x (u x)) A :=
      sum_le_sum fun x _ => (need_attained cont L stock x).2 ⟨u x, rfl⟩
    rw [demand_work] at le
    have h := (feasible_iff hb (fun _ => le_max_right _ _)).mp ok B
    rw [ports_cut] at h
    have sub : B.image L ⊆ A := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    exact le.trans (h.trans (cut_mono hb p univ sub))
  · intro cuts
    choose u hu using fun x => (need_attained cont L stock x).1
    refine ⟨u, (feasible_iff hb (fun _ => le_max_right _ _)).mpr ?_⟩
    intro A
    have h := cuts (A.image L)
    rw [← show (fun x => work L stock service x (u x)) = need L stock service
      from funext hu, demand_work] at h
    rw [ports_cut]
    apply le_trans _ h
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem L hj⟩)
      (fun _ _ _ => le_max_right _ _)

/-- Finite compensation law for the full two-stage contract. -/
theorem compensation_iff (cont : ∀ j, Continuous (service j)) (hb : 0 ≤ b)
    (he : 0 ≤ e) (ht : 0 ≤ t) :
    Restores L p (reinforced b e t) stock service ↔
      Reachable p b e (need L stock service) ∧ minimum p b e (need L stock service) ≤ t :=
  (restores_iff cont (fun i => add_nonneg (hb i) (mul_nonneg ht (he i)))).trans
    (feasible_iff_minimum hb he (need_nonneg cont L stock) ht)

/-- An inaccessible deficient cut rules out every size of the chosen
intervention, even after reoptimizing the final announcements. -/
theorem no_restoration_iff (cont : ∀ j, Continuous (service j))
    (hb : 0 ≤ b) (he : 0 ≤ e) :
    (¬ ∃ t, 0 ≤ t ∧ Restores L p (reinforced b e t) stock service) ↔
      ∃ A, cut p e A = 0 ∧ cut p b A < demand (need L stock service) A := by
  rw [← impossible_iff hb he (need_nonneg cont _ _)]
  apply not_congr
  apply exists_congr
  intro t
  exact and_congr_right (fun ht =>
    restores_iff cont (fun i => add_nonneg (hb i) (mul_nonneg ht (he i))))

open Diagnostic in
/-- Dated histories with capacity R times the duration of their phase
recover exactly the original causal contract of note 03. -/
theorem uniform_iff {K C : Type*} [Fintype K] [Nonempty K] [Fintype C] [DecidableEq C]
    {h : K → ℝ} (P : K → X → C) (cont : ∀ j, Continuous (service j))
    (hh : ∀ k, 0 < h k) (ht : 0 ≤ t) :
    Restores L (cell P) (fun a => t * h a.1) stock service ↔
      Resolves L P h stock service t := by
  have nn : 0 ≤ (fun a : K × C => t * h a.1) := fun a => mul_nonneg ht (hh a.1).le
  rw [restores_iff cont nn, feasible_iff nn (need_nonneg cont _ _),
    resolves_iff_rate cont hh ht, rate_le hh ht]
  apply forall_congr'
  intro A
  rw [← history_cut, ← cut_scale]

end TST.V10.Compensation
