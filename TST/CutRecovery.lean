module

public import TST.CutPeak
public import TST.StockAccounting

@[expose] public section
noncomputable section
namespace TST.Capacity.Recovery
open Finset MeasureTheory

variable {J I : Type*} [DecidableEq J] [Fintype I]
variable {p : I → Finset J} {μ : I → ℝ} {a q C : J → ℝ} {T t : ℝ}

/-- Strict service margin on every nonempty cut. -/
def Stable (p : I → Finset J) (μ : I → ℝ) (a : J → ℝ) : Prop :=
  ∀ A : Finset J, A.Nonempty → demand a A < cut p μ A

def delay (p : I → Finset J) (μ : I → ℝ) (a q : J → ℝ) (A : Finset J) :=
  demand q A / (cut p μ A - demand a A)

@[simp] theorem delay_empty (p : I → Finset J) (μ : I → ℝ) (a q : J → ℝ) :
    delay p μ a q ∅ = 0 := by simp [delay, demand]

variable [Fintype J]

/-- The empty cut contributes zero. It also covers the empty type space. -/
def time (p : I → Finset J) (μ : I → ℝ) (a q : J → ℝ) :=
  univ.sup' univ_nonempty (delay p μ a q)

theorem delay_le (p : I → Finset J) (μ : I → ℝ) (a q : J → ℝ) (A : Finset J) :
    delay p μ a q A ≤ time p μ a q :=
  le_sup' (delay p μ a q) (mem_univ A)

theorem time_nonneg (p : I → Finset J) (μ : I → ℝ) (a q : J → ℝ) :
    0 ≤ time p μ a q := by simpa using delay_le p μ a q ∅

theorem time_le_iff (hs : Stable p μ a) (ht : 0 ≤ T) :
    time p μ a q ≤ T ↔ ∀ A, demand q A + T * demand a A ≤ T * cut p μ A := by
  simp only [time, sup'_le_iff, mem_univ, forall_const]
  apply forall_congr'
  intro A
  by_cases ne : A.Nonempty
  · rw [delay, div_le_iff₀ (sub_pos.mpr (hs A ne)), mul_sub, le_sub_iff_add_le]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [ht, demand, cut]

theorem time_zero_iff (hs : Stable p μ a) (hq : 0 ≤ q) :
    time p μ a q = 0 ↔ q = 0 := by
  rw [le_antisymm_iff, and_iff_left (time_nonneg _ _ _ _), time_le_iff hs le_rfl]
  constructor
  · intro h
    funext j
    exact le_antisymm (by simpa [demand] using h {j}) (hq j)
  · rintro rfl A
    simp [demand]

theorem worst_delay [Nonempty J] (hs : Stable p μ a) (hq : 0 ≤ q) :
    IsGreatest ((delay p μ a q) '' {A | A.Nonempty}) (time p μ a q) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, _, eq⟩ := exists_mem_eq_sup' univ_nonempty (delay p μ a q)
    by_cases ne : A.Nonempty
    · exact ⟨A, ne, eq.symm⟩
    have zero : time p μ a q = 0 := eq.trans (by simp [not_nonempty_iff_eq_empty.mp ne])
    refine ⟨univ, univ_nonempty, ?_⟩
    rw [zero, (time_zero_iff hs hq).mp zero]
    simp [delay, demand]
  · rintro _ ⟨A, _, rfl⟩
    exact delay_le _ _ _ _ _

theorem arrivals_feasible (hm : 0 ≤ μ) (ha : 0 ≤ a) (hs : Stable p μ a) :
    a ∈ feasible p μ := by
  apply (feasible_iff hm ha).mpr
  intro A
  by_cases ne : A.Nonempty
  · exact (hs A ne).le
  · simp [not_nonempty_iff_eq_empty.mp ne, demand, cut]

/-- The candidate drainage rates are routable at any positive admissible deadline. -/
theorem drain_feasible (hm : 0 ≤ μ) (ha : 0 ≤ a) (hq : 0 ≤ q) (hs : Stable p μ a)
    (ht : 0 < T) (bound : time p μ a q ≤ T) :
    (fun j => a j + q j / T) ∈ feasible p μ := by
  apply (feasible_iff hm (fun j => add_nonneg (ha j) (div_nonneg (hq j) ht.le))).mpr
  intro A
  have h := (time_le_iff hs ht.le).mp bound A
  change (∑ j ∈ A, (a j + q j / T)) ≤ _
  rw [sum_add_distrib, ← sum_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ ht]
  unfold demand at h
  linarith

/-- Integrated balance for locally integrable service, allowing rate switches. -/
def stock (a q : J → ℝ) (r : ℝ → J → ℝ) (t : ℝ) (j : J) :=
  q j + t * a j - ∫ s in (0 : ℝ)..t, r s j

/-- Competitors may vary their service arbitrarily subject to feasibility
and stock bounds. Only a hit is required, not maintenance after the hit. -/
structure Hits (p : I → Finset J) (μ : I → ℝ) (a q C : J → ℝ)
    (r : ℝ → J → ℝ) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  routed : ∀ t, 0 ≤ t → r t ∈ feasible p μ
  integrable : ∀ t, 0 ≤ t → ∀ j, IntervalIntegrable (fun s => r s j) volume 0 t
  safe : ∀ t, 0 ≤ t → ∀ j, stock a q r t j ∈ Set.Icc 0 (C j)
  hit : stock a q r T = 0

variable {r : ℝ → J → ℝ}

omit [DecidableEq J] in
theorem Hits.volume_eq (h : Hits p μ a q C r T) (j : J) :
    (∫ s in (0 : ℝ)..T, r s j) = q j + T * a j :=
  (sub_eq_zero.mp (congrFun h.hit j)).symm

/-- Every time-varying feasible service satisfies the integrated cut bounds. -/
theorem Hits.cut_bound (h : Hits p μ a q C r T) (hm : 0 ≤ μ) (A : Finset J) :
    demand q A + T * demand a A ≤ T * cut p μ A := by
  have integ := fun j (_ : j ∈ A) => h.integrable T h.nonneg j
  have sums : IntervalIntegrable (fun s => ∑ j ∈ A, r s j) volume 0 T := by
    convert IntervalIntegrable.sum A integ using 1
    ext s
    rw [Finset.sum_apply]
  have bound := intervalIntegral.integral_mono_on h.nonneg sums
    (intervalIntegrable_const : IntervalIntegrable (fun _ => cut p μ A) volume 0 T)
    (fun s hs => (feasible_iff hm (feasible_nonneg (h.routed s hs.1))).mp (h.routed s hs.1) A)
  rw [intervalIntegral.integral_finsetSum integ, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero] at bound
  simp_rw [h.volume_eq] at bound
  simpa only [sum_add_distrib, ← mul_sum, demand] using bound

theorem Hits.lower (h : Hits p μ a q C r T) (hm : 0 ≤ μ) (hs : Stable p μ a) :
    time p μ a q ≤ T := (time_le_iff hs h.nonneg).mpr (h.cut_bound hm)

/-- Drain until T, then route the arrivals alone. -/
def service (a q : J → ℝ) (T s : ℝ) : J → ℝ :=
  if s < T then fun j => a j + q j / T else a

section Trajectory
omit [DecidableEq J] [Fintype J]

private theorem segment {u v k : ℝ} {f : ℝ → ℝ} (le : u ≤ v)
    (eq : ∀ s ∈ Set.Ioo u v, f s = k) :
    IntervalIntegrable f volume u v ∧ (∫ s in u..v, f s) = (v - u) * k := by
  have same : Set.EqOn f (fun _ => k) (Set.uIoo u v) := by
    rw [Set.uIoo_of_le le]
    exact eq
  refine ⟨intervalIntegrable_const.congr_uIoo same.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo same, intervalIntegral.integral_const, smul_eq_mul]

private theorem before (a q : J → ℝ) (ht : 0 ≤ t) (le : t ≤ T) (j : J) :
    IntervalIntegrable (fun s => service a q T s j) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, service a q T s j) = (t - 0) * (a j + q j / T) :=
  segment ht fun s h => by simp [service, h.2.trans_le le]

private theorem after (a q : J → ℝ) (le : T ≤ t) (j : J) :
    IntervalIntegrable (fun s => service a q T s j) volume T t ∧
      (∫ s in T..t, service a q T s j) = (t - T) * a j :=
  segment le fun s h => by simp [service, h.1.not_gt]

theorem service_integrable (a q : J → ℝ) (hT : 0 ≤ T) (ht : 0 ≤ t) (j : J) :
    IntervalIntegrable (fun s => service a q T s j) volume 0 t := by
  rcases le_total t T with h | h
  · exact (before a q ht h j).1
  · exact (before a q hT le_rfl j).1.trans (after a q h j).1

theorem stock_before (a q : J → ℝ) (ht : 0 ≤ t) (le : t ≤ T) (j : J) :
    stock a q (service a q T) t j = (1 - t / T) * q j := by
  rw [stock, (before a q ht le j).2]
  ring

theorem stock_after (a q : J → ℝ) (hT : 0 ≤ T) (zero : T = 0 → q = 0)
    (le : T ≤ t) (j : J) : stock a q (service a q T) t j = 0 := by
  obtain ⟨hi, ei⟩ := before a q hT le_rfl j
  obtain ⟨hf, ef⟩ := after a q le j
  rw [stock, ← intervalIntegral.integral_add_adjacent_intervals hi hf, ei, ef]
  by_cases z : T = 0
  · rw [zero z, z]
    simp
  · field_simp
    ring

theorem stock_bounds (a : J → ℝ) (hq : 0 ≤ q) (hT : 0 ≤ T) (zero : T = 0 → q = 0)
    (ht : 0 ≤ t) (j : J) : stock a q (service a q T) t j ∈ Set.Icc 0 (q j) := by
  rcases lt_or_ge t T with h | h
  · rw [stock_before a q ht h.le]
    have frac := (div_le_one (ht.trans_lt h)).mpr h.le
    exact ⟨mul_nonneg (sub_nonneg.mpr frac) (hq j),
      mul_le_of_le_one_left (hq j) (sub_le_self _ (div_nonneg ht hT))⟩
  · rw [stock_after a q hT zero h]
    exact ⟨le_rfl, hq j⟩

end Trajectory

/-- A single switch suffices for every deadline at least as large as the cut bound. -/
theorem service_hits (hm : 0 ≤ μ) (ha : 0 ≤ a) (hq : 0 ≤ q) (cap : q ≤ C)
    (hs : Stable p μ a) (bound : time p μ a q ≤ T) :
    Hits p μ a q C (service a q T) T := by
  have hT := (time_nonneg _ _ _ _).trans bound
  have zero : T = 0 → q = 0 := fun h =>
    (time_zero_iff hs hq).mp (le_antisymm (bound.trans_eq h) (time_nonneg _ _ _ _))
  refine ⟨hT, ?_, fun _ ht => service_integrable a q hT ht, ?_, ?_⟩
  · intro s hs'
    unfold service
    split
    next h => exact drain_feasible hm ha hq hs (hs'.trans_lt h) bound
    next => exact arrivals_feasible hm ha hs
  · intro t ht j
    exact Set.Icc_subset_Icc_right (cap j) (stock_bounds a hq hT zero ht j)
  · exact funext (stock_after a q hT zero le_rfl)

/-- Theorem 28.5. Minimum over all admissible hits, maximum over nonempty cuts. -/
theorem min_max [Nonempty J] (hm : 0 ≤ μ) (ha : 0 ≤ a) (hq : 0 ≤ q) (cap : q ≤ C)
    (hs : Stable p μ a) :
    IsLeast {T | ∃ r, Hits p μ a q C r T} (time p μ a q) ∧
    IsGreatest ((delay p μ a q) '' {A | A.Nonempty}) (time p μ a q) := by
  refine ⟨⟨⟨_, service_hits hm ha hq cap hs le_rfl⟩, ?_⟩, worst_delay hs hq⟩
  rintro T ⟨r, h⟩
  exact h.lower hm hs

/-- The optimal path is nonincreasing componentwise, including across the switch. -/
theorem optimal_antitone (hs : Stable p μ a) (hq : 0 ≤ q) (j : J) :
    AntitoneOn (fun s => stock a q (service a q (time p μ a q)) s j) (Set.Ici 0) := by
  intro s h₁ t h₂ le
  dsimp only
  have ht := time_nonneg p μ a q
  have zero := (time_zero_iff hs hq).mp
  rcases le_total t (time p μ a q) with h | h
  · rw [stock_before a q h₂ h, stock_before a q h₁ (le.trans h)]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right le ht) _) (hq j)
  · rw [stock_after a q ht zero h]
    exact (stock_bounds a hq ht zero h₁ j).1

/-- No sequence of instantaneous routing choices is needed. Two fixed flow
matrices implement the entire trajectory, including a zero deadline. -/
theorem service_routings (hm : 0 ≤ μ) (ha : 0 ≤ a) (hq : 0 ≤ q) (cap : q ≤ C)
    (hs : Stable p μ a) (bound : time p μ a q ≤ T) :
    ∃ f g : J → I → ℝ, load f ≤ μ ∧ load g ≤ μ ∧
      ∀ s, 0 ≤ s → Routing p univ (service a q T s) (if s < T then f else g) := by
  have h := service_hits hm ha hq cap hs bound
  obtain ⟨f, rf, cf⟩ := h.routed 0 le_rfl
  obtain ⟨g, rg, cg⟩ := arrivals_feasible hm ha hs
  refine ⟨f, g, cf, cg, fun s h₀ => ?_⟩
  by_cases lt : s < T
  · simpa only [service, ite_eq_left lt, ite_eq_left (h₀.trans_lt lt)] using rf
  · simpa only [service, ite_eq_right lt] using rg

/-- Exact deadline test with maintenance of zero after the deadline. -/
theorem deadline_iff (hm : 0 ≤ μ) (ha : 0 ≤ a) (hq : 0 ≤ q) (cap : q ≤ C)
    (hs : Stable p μ a) :
    (∃ r, Hits p μ a q C r T ∧ ∀ t, T ≤ t → stock a q r t = 0) ↔ time p μ a q ≤ T := by
  constructor
  · rintro ⟨_, hit, _⟩
    exact hit.lower hm hs
  · intro bound
    have hit := service_hits hm ha hq cap hs bound
    refine ⟨_, hit, fun t le => funext (stock_after a q hit.nonneg ?_ le)⟩
    exact fun h => (time_zero_iff hs hq).mp
      (le_antisymm (bound.trans_eq h) (time_nonneg _ _ _ _))

/-- The window ending at the hit records all initial stock plus arrivals. -/
def account (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 ≤ T) (j : J) : Balance.Window where
  input := T * a j
  resolved := q j + T * a j
  delta := -q j
  input_nonneg := mul_nonneg ht (ha j)
  resolved_nonneg := add_nonneg (hq j) (mul_nonneg ht (ha j))
  balance := by ring

omit [DecidableEq J] in
theorem Hits.account_resolved (h : Hits p μ a q C r T) (ha : 0 ≤ a) (hq : 0 ≤ q) (j : J) :
    (account ha hq h.nonneg j).resolved = ∫ s in (0 : ℝ)..T, r s j :=
  (h.volume_eq j).symm

omit [DecidableEq J] [Fintype J] in
theorem account_alpha (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 ≤ T) (j : J)
    (pos : 0 < q j + T * a j) :
    (account ha hq ht j).ratio = .finite (T * a j / (q j + T * a j)) :=
  Balance.finite_ratio _ pos

omit [DecidableEq J] [Fintype J] in
theorem account_inactive (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 ≤ T) (j : J)
    (zero : q j + T * a j = 0) : (account ha hq ht j).ratio = .inactive := by
  have hi : T * a j = 0 := by
    have nonneg : 0 ≤ T * a j := mul_nonneg ht (ha j)
    have init : 0 ≤ q j := hq j
    linarith
  exact (Balance.zero_resolution (account ha hq ht j) zero).2.1.mpr hi

variable {K : Type*} [Fintype K] {p' : K → Finset J} {μ' : K → ℝ}

theorem time_preserved (same : cut p μ = cut p' μ') (a q : J → ℝ) :
    time p μ a q = time p' μ' a q := by
  unfold time delay
  rw [same]

theorem account_preserved (same : cut p μ = cut p' μ') (ha : 0 ≤ a) (hq : 0 ≤ q) (j : J) :
    account ha hq (time_nonneg p μ a q) j = account ha hq (time_nonneg p' μ' a q) j := by
  unfold account
  simp only [time_preserved same]

namespace Example

/-- One type and one resource with strict spare capacity. -/
def port (_ : Unit) : Finset Unit := {()}

theorem single_time {m x y : ℝ} (lt : x < m) (hy : 0 ≤ y) :
    Stable port (fun _ => m) (fun _ => x) ∧
    time port (fun _ => m) (fun _ => x) (fun _ => y) = y / (m - x) := by
  have only (A : Finset Unit) (h : A.Nonempty) : A = {()} := by
    obtain ⟨⟨⟩, mem⟩ := h
    ext j
    cases j
    simp [mem]
  have hs : Stable port (fun _ => m) (fun _ => x) := by
    intro A ne
    rw [only A ne]
    simpa [demand, cut, cutOn, contribution, port] using lt
  obtain ⟨A, ne, eq⟩ := (worst_delay hs (q := fun _ => y) (fun _ => hy)).1
  refine ⟨hs, eq.symm.trans ?_⟩
  rw [only A ne]
  simp [delay, demand, cut, cutOn, contribution, port]

/-- Same initial stock and same finite alpha, yet different optimal times
when arrivals and available service are both halved. -/
theorem alpha_not_time :
    let q : Unit → ℝ := fun _ => 2
    let a : Unit → ℝ := fun _ => 2
    let b : Unit → ℝ := fun _ => 1
    let μ : Unit → ℝ := fun _ => 4
    let ν : Unit → ℝ := fun _ => 2
    let hq : 0 ≤ q := fun _ => by norm_num [q]
    let ha : 0 ≤ a := fun _ => by norm_num [a]
    let hb : 0 ≤ b := fun _ => by norm_num [b]
    Stable port μ a ∧ Stable port ν b ∧
    time port μ a q = 1 ∧ time port ν b q = 2 ∧
    (account ha hq (time_nonneg port μ a q) ()).ratio = .finite (1 / 2) ∧
    (account hb hq (time_nonneg port ν b q) ()).ratio = .finite (1 / 2) := by
  intro q a b μ ν hq ha hb
  obtain ⟨s, t⟩ := single_time (show (2 : ℝ) < 4 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨s', t'⟩ := single_time (show (1 : ℝ) < 2 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)
  have one : time port μ a q = 1 := t.trans (by norm_num)
  have two : time port ν b q = 2 := t'.trans (by norm_num)
  refine ⟨s, s', one, two, ?_, ?_⟩
  · rw [account_alpha] <;> rw [one] <;> norm_num [a, q]
  · rw [account_alpha] <;> rw [two] <;> norm_num [b, q]

end Example
end TST.Capacity.Recovery
