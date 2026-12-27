module

public import TST.V10.Preparation
public import TST.V10.Rupture
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Lattice

@[expose] public section
noncomputable section
namespace TST.V10.Preparation
open Finset

variable {J X U K C Ω I : Type*}

/-- Without preparation, only the terminal announcements can cover the stock. -/
theorem zero_rate_iff [Fintype J] [Fintype K] [Fintype C]
    (L : J → X) (P : K → X → C) (h : K → ℝ) (stock : J → ℝ) (service : J → U → ℝ) :
    Resolves L P h stock service 0 ↔
      ∃ u : X → U, ∀ j, stock j ≤ service j (u (L j)) := by
  constructor
  · rintro ⟨u, f, nn, _, budget, deliver⟩
    have zero (j a) : f j a = 0 := by
      have le := (single_le_sum (f := fun i => f i a) (fun i _ => nn i a)
        (mem_univ j)).trans (budget a)
      exact le_antisymm (by simpa using le) (nn j a)
    exact ⟨u, fun j => by simpa [zero] using deliver j⟩
  · rintro ⟨u, ok⟩
    exact ⟨u, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl,
      by simp, fun j => by simpa using ok j⟩

/-- Each component maximum must be attained on the leaf. The maximizing
scenario may differ between sites. -/
def Envelope (L : Ω → X) (q : Ω → I → ℝ) (e : X → I → ℝ) : Prop :=
  (∀ ω i, q ω i ≤ e (L ω) i) ∧ (∀ x i, ∃ ω, L ω = x ∧ q ω i = e x i)

theorem envelope_exists [Fintype Ω] {L : Ω → X} (onto : Function.Surjective L)
    (q : Ω → I → ℝ) : ∃ e, Envelope L q e := by
  classical
  have att (x : X) (i : I) : ∃ ω, L ω = x ∧ ∀ z, L z = x → q z i ≤ q ω i := by
    obtain ⟨z, hz⟩ := onto x
    obtain ⟨ω, hω, best⟩ := (univ.filter fun j => L j = x).exists_max_image
      (fun j => q j i) ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    exact ⟨ω, (mem_filter.mp hω).2, fun j hj => best j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  choose ω hω hmax using att
  exact ⟨fun x i => q (ω x i) i, fun z i => hmax (L z) i z rfl,
    fun x i => ⟨ω x i, hω x i, rfl⟩⟩

def Covers (m : U → I → ℝ) (a : I → ℝ) (s : ℝ) : Prop :=
  ∃ u, ∀ i, s * a i ≤ m u i

/-- A single action per observed cell, chosen before the scenario is known. -/
def Common (L : Ω → X) (q : Ω → I → ℝ) (m : U → I → ℝ) (s : ℝ) : Prop :=
  ∃ u : X → U, ∀ ω i, s * q ω i ≤ m (u (L ω)) i

variable {L : Ω → X} {q : Ω → I → ℝ} {e : X → I → ℝ} {s : ℝ}

theorem resolves_zero_common [Fintype Ω] [Fintype I] [Fintype K] [Fintype C]
    (P : K → X → C) (h : K → ℝ) (m : U → I → ℝ) :
    Resolves (fun j : Ω × I => L j.1) P h (fun j => s * q j.1 j.2)
      (fun j u => m u j.2) 0 ↔ Common L q m s := by
  rw [zero_rate_iff]
  simp only [Common, Prod.forall]

theorem common_iff (env : Envelope L q e) (m : U → I → ℝ) (hs : 0 ≤ s) :
    Common L q m s ↔ ∀ x, Covers m (e x) s := by
  constructor
  · rintro ⟨u, ok⟩ x
    refine ⟨u x, fun i => ?_⟩
    obtain ⟨ω, rfl, eq⟩ := env.2 x i
    rw [← eq]
    exact ok ω i
  · intro feasible
    unfold Covers at feasible
    choose u hu using feasible
    exact ⟨u, fun ω i => (mul_le_mul_of_nonneg_left (env.1 ω i) hs).trans (hu (L ω) i)⟩

/-- Equation (5). The least of the attained cell thresholds is itself
attained by a common policy. No joint scenario maximizing all sites is assumed. -/
theorem common_max (env : Envelope L q e) {m : U → I → ℝ} {limit : X → ℝ}
    (nn : ∀ x i, 0 ≤ e x i) (best : ∀ x, IsGreatest {z | Covers m (e x) z} (limit x))
    (least : IsLeast (Set.range limit) s) (hs : 0 ≤ s) :
    IsGreatest {z | 0 ≤ z ∧ Common L q m z} s := by
  refine ⟨⟨hs, (common_iff env m hs).mpr ?_⟩, ?_⟩
  · intro x
    obtain ⟨u, hu⟩ := (best x).1
    exact ⟨u, fun i => (mul_le_mul_of_nonneg_right
      (least.2 ⟨x, rfl⟩) (nn x i)).trans (hu i)⟩
  · rintro z ⟨pos, ok⟩
    obtain ⟨x, eq⟩ := least.1
    exact ((best x).2 ((common_iff env m pos).mp ok x)).trans_eq eq

/-- Without deadlines, a positive announcement at site i guarantees
uᵢ (bᵢ − (Wu)ᵢ) units. A negative margin cannot cover a nonnegative stock. -/
def volumes [Fintype I] (W : I → I → ℝ) (b : I → ℝ)
    (u : {v : I → ℝ // ∀ i, 0 < v i}) (i : I) :=
  (b i - ∑ j, W i j * u.val j) * u.val i

theorem covers_iff_feasible [Fintype I] (W : I → I → ℝ) (b a : I → ℝ) (s : ℝ) :
    Covers (volumes W b) a s ↔ Network.feasible a W b s := by
  constructor
  · rintro ⟨u, ok⟩
    exact ⟨u.val, u.property, fun i =>
      le_sub_iff_add_le.mp ((div_le_iff₀ (u.property i)).mpr (ok i))⟩
  · rintro ⟨u, pos, ok⟩
    exact ⟨⟨u, pos⟩, fun i => (div_le_iff₀ (pos i)).mp (le_sub_iff_add_le.mpr (ok i))⟩

section Compact
variable [Fintype I] [Nonempty I] [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    {m : U → I → ℝ}

/-- The maximum per leaf exists, including when every announcement
leaves some site with zero realizable volume. -/
theorem cell_max_exists (cont : ∀ i, Continuous fun u => m u i)
    {a : I → ℝ} (pos : ∀ i, 0 < a i) :
    ∃ r, IsGreatest {z | Covers m a z} r := by
  let score (u : U) := univ.inf' univ_nonempty (fun i => m u i / a i)
  have hc : Continuous score := Continuous.finset_inf'_apply
    (f := fun i u => m u i / a i) univ_nonempty (fun i _ => (cont i).div_const _)
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨score u, ⟨u, fun i => ?_⟩, ?_⟩
  · exact (le_div_iff₀ (pos i)).mp (inf'_le (fun j => m u j / a j) (mem_univ i))
  · rintro z ⟨v, hz⟩
    exact le_trans ((le_inf'_iff univ_nonempty _).mpr
      (fun i _ => (le_div_iff₀ (pos i)).mpr (hz i))) (hu (Set.mem_univ v))

/-- Theorem 3 for compact announcement domains. Construct the envelope,
the cell thresholds and their minimum instead of assuming certificates. -/
theorem threshold_exists [Fintype Ω] [Fintype X] [Nonempty X]
    (onto : Function.Surjective L) (pos : ∀ ω i, 0 < q ω i)
    (cont : ∀ i, Continuous fun u => m u i) (nn : ∀ u i, 0 ≤ m u i) :
    ∃ e r s, Envelope L q e ∧
      (∀ x, IsGreatest {z | Covers m (e x) z} (r x)) ∧
      IsLeast (Set.range r) s ∧ IsGreatest {z | 0 ≤ z ∧ Common L q m z} s := by
  obtain ⟨e, env⟩ := envelope_exists onto q
  have ep (x i) : 0 < e x i := by
    obtain ⟨ω, _, eq⟩ := env.2 x i
    exact (pos ω i).trans_eq eq
  choose r best using fun x => cell_max_exists cont (ep x)
  obtain ⟨x, _, low⟩ := univ.exists_min_image r univ_nonempty
  have least : IsLeast (Set.range r) (r x) := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact low y (mem_univ _)
  have nonneg : 0 ≤ r x :=
    (best x).2 ⟨Classical.arbitrary U, fun i => by simpa using nn (Classical.arbitrary U) i⟩
  exact ⟨e, r, r x, env, best, least, common_max env (fun y i => (ep y i).le) best least nonneg⟩

end Compact

end TST.V10.Preparation
