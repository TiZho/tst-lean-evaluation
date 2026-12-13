module

public import TST.CutProfiles
public import TST.CriticalMargin
public import TST.ScaleCovariance

@[expose] public section
noncomputable section
namespace TST.Replication
open Finset Capacity Capacity.Critical Capacity.Recovery

variable {J I K : Type*} {n : ℕ} {p : I → Finset J} {c : I → ℝ} {a d q : J → ℝ}

/-- The first coordinate identifies a physically distinct copy. Each has
the same access profile and capacity as the original resource. -/
def copies {α : Type*} (n : ℕ) (f : I → α) (i : Fin n × I) := f i.2

theorem copies_nonneg (n : ℕ) (hc : 0 ≤ c) : 0 ≤ copies n c := fun i => hc i.2

section Cuts
variable [Fintype I] [DecidableEq J]

theorem cut_copies (n : ℕ) (p : I → Finset J) (c : I → ℝ) (A : Finset J) :
    cut (copies n p) (copies n c) A = n * cut p c A := by
  simp [cut, cutOn, Fintype.sum_prod_type, copies, nsmul_eq_mul]

theorem weight_copies (n : ℕ) (p : I → Finset J) (c : I → ℝ) (B : Finset J) :
    weight (copies n p) (copies n c) B = n * weight p c B := by
  simp [weight, Fintype.sum_prod_type, copies, nsmul_eq_mul]

theorem peak_copies (hn : 0 < n) (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) :
    peak (copies n p) (copies n c) (scaled n d) = peak p c d := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  apply iSup_congr
  intro A
  rw [ratio, ratio, cut_copies, demand_scale, ENNReal.ofReal_mul pos.le,
    ENNReal.ofReal_mul pos.le,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_ne_zero_iff.mpr pos) ENNReal.ofReal_ne_top]

theorem stable_copies (hn : 0 < n) :
    Stable (copies n p) (copies n c) (scaled n a) ↔ Stable p c a := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [Stable, demand_scale, cut_copies, mul_lt_mul_iff_right₀ pos]

variable [Fintype J]

omit [DecidableEq J] in
/-- Copying a concrete routing gives each replica its original load. -/
theorem copy_routing (n : ℕ) {f : J → I → ℝ} (route : Routing p univ d f)
    (bound : load f ≤ c) :
    Routing (copies n p) univ (scaled n d) (fun j => copies n (f j)) ∧
    load (fun j => copies n (f j)) ≤ copies n c := by
  refine ⟨⟨fun j i => route.nonneg j i.2, fun j i => route.support j i.2, ?_⟩,
    fun i => bound i.2⟩
  intro j
  simp [Fintype.sum_prod_type, copies, route.volume, nsmul_eq_mul, scaled]

/-- 33.1. Every demand feasible on the copies comes from an original demand.
Conversely, an explicit routing realizes every scaled feasible demand. -/
theorem feasible_copies (hn : 0 < n) (p : I → Finset J) (hc : 0 ≤ c) :
    feasible (copies n p) (copies n c) = scaled n '' feasible p c := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  ext y
  constructor
  · intro fit
    let x := scaled (n : ℝ)⁻¹ y
    have nonneg : 0 ≤ x := scaled_nonneg (feasible_nonneg fit) (inv_nonneg.mpr pos.le)
    have eq : scaled n x = y := by
      funext j
      exact mul_inv_cancel_left₀ pos.ne' (y j)
    refine ⟨x, (feasible_iff hc nonneg).mpr ?_, eq⟩
    intro A
    have le := (feasible_iff (copies_nonneg n hc) (feasible_nonneg fit)).mp fit A
    rw [← eq, demand_scale, cut_copies] at le
    exact le_of_mul_le_mul_left le pos
  · rintro ⟨x, ⟨f, route, bound⟩, rfl⟩
    exact ⟨_, copy_routing n route bound⟩

theorem profiles_copies (hn : 0 < n) (p : I → Finset J) (c : I → ℝ) :
    profiles (copies n p) (copies n c) = profiles p c := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [profiles, weight_copies, mul_pos_iff_of_pos_left pos]

theorem time_copies (hn : 0 < n) (p : I → Finset J) (c : I → ℝ) (a q : J → ℝ) :
    time (copies n p) (copies n c) (scaled n a) (scaled n q) = time p c a q := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold time
  apply sup'_congr univ_nonempty rfl
  intro A _
  rw [delay, delay, cut_copies, demand_scale, demand_scale, ← mul_sub,
    mul_div_mul_left _ _ pos.ne']

theorem fixed_stock_time (hn : 0 < n) (p : I → Finset J) (c : I → ℝ) (a q : J → ℝ) :
    time (copies n p) (copies n c) (scaled n a) q = time p c a q / n := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have term (A : Finset J) :
      delay (copies n p) (copies n c) (scaled n a) q A = delay p c a q A / n := by
    rw [delay, delay, cut_copies, demand_scale, ← mul_sub]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  apply le_antisymm
  · apply (sup'_le_iff univ_nonempty _).mpr
    intro A _
    rw [term]
    exact div_le_div_of_nonneg_right (delay_le _ _ _ _ _) pos.le
  · obtain ⟨A, _, eq⟩ := exists_mem_eq_sup' univ_nonempty (delay p c a q)
    unfold time
    rw [eq, ← term]
    exact le_sup' _ (mem_univ A)

/-- Actual minimum over all safe recovery schedules, with maintenance of zero.
The numerical time laws are used only under strict service margins. -/
theorem optimal_times (hn : 0 < n) (hc : 0 ≤ c) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (stable : Stable p c a) :
    IsLeast {T | Clears p c a q T} (time p c a q) ∧
    IsLeast {T | Clears (copies n p) (copies n c) (scaled n a) (scaled n q) T}
      (time p c a q) ∧
    IsLeast {T | Clears (copies n p) (copies n c) (scaled n a) q T}
      (time p c a q / n) := by
  have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have copied := (stable_copies hn).mpr stable
  have base := fun {T : ℝ} => Recovery.deadline_iff (T := T) hc ha hq le_rfl stable
  have both := fun {T : ℝ} => Recovery.deadline_iff (T := T) (copies_nonneg n hc)
    (scaled_nonneg ha nn) (scaled_nonneg hq nn) le_rfl copied
  have fixed := fun {T : ℝ} => Recovery.deadline_iff (T := T) (copies_nonneg n hc)
    (scaled_nonneg ha nn) hq le_rfl copied
  refine ⟨⟨base.mpr le_rfl, fun _ h => base.mp h⟩, ?_, ?_⟩
  · rw [← time_copies hn p c a q]
    exact ⟨both.mpr le_rfl, fun _ h => both.mp h⟩
  · rw [← fixed_stock_time hn p c a q]
    exact ⟨fixed.mpr le_rfl, fun _ h => fixed.mp h⟩

end Cuts

section Trajectory

theorem service_copies (n : ℕ) (a q : J → ℝ) (T s : ℝ) (j : J) :
    service (scaled n a) (scaled n q) T s j = n * service a q T s j := by
  unfold service
  split <;> simp [scaled, mul_add, mul_div_assoc]

theorem stock_copies (n : ℕ) (a q : J → ℝ) (T t : ℝ) (j : J) :
    stock (scaled n a) (scaled n q) (service (scaled n a) (scaled n q) T) t j =
      n * stock a q (service a q T) t j := by
  simp only [stock, service_copies, intervalIntegral.integral_const_mul, scaled]
  ring

/-- A window records the two gross volumes of the explicit drainage policy. -/
def Records (a q : J → ℝ) (T l r : ℝ) (j : J) (w : Balance.Window) : Prop :=
  w.input = (r - l) * a j ∧ w.resolved = ∫ s in l..r, service a q T s j

theorem records_copies (hn : 0 < n) {T l r : ℝ} {j : J} {w : Balance.Window}
    (record : Records a q T l r j w) :
    Records (scaled n a) (scaled n q) T l r j
      (StockAccounting.scale w n (by exact_mod_cast hn)) := by
  constructor
  · simp only [StockAccounting.scale, scaled, record.1]
    ring
  · simp only [StockAccounting.scale, service_copies, intervalIntegral.integral_const_mul,
      record.2]

theorem indicators (hn : 0 < n) {T l r : ℝ} {j : J} {w w' : Balance.Window}
    (record : Records a q T l r j w)
    (record' : Records (scaled n a) (scaled n q) T l r j w') (C t : ℝ) :
    w'.ratio = w.ratio ∧ w'.resolved / (n * C) = w.resolved / C ∧
    stock (scaled n a) (scaled n q) (service (scaled n a) (scaled n q) T) t j / (n * C) =
      stock a q (service a q T) t j / C := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have copy := records_copies hn record
  have hin := record'.1.trans copy.1.symm
  have hout := record'.2.trans copy.2.symm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Balance.Window.ratio, hin, hout] using!
      (StockAccounting.unit_invariance w pos 0 C).1
  · rw [hout]
    exact mul_div_mul_left _ _ pos.ne'
  · rw [stock_copies, mul_div_mul_left _ _ pos.ne']

end Trajectory

section Equivalence
variable [Fintype I] [Fintype K] [DecidableEq J] {p' : K → Finset J} {b : K → ℝ}

/-- 33.3. Equality of cut signatures survives replication even when the
underlying resource types differ. -/
theorem signature_copies (n : ℕ) (same : cut p c = cut p' b) :
    cut (copies n p) (copies n c) = cut (copies n p') (copies n b) := by
  funext A
  rw [cut_copies, cut_copies, same]

variable [Fintype J]

theorem equivalent_copies (n : ℕ) (hc : 0 ≤ c) (hb : 0 ≤ b) (same : cut p c = cut p' b)
    (d a q : J → ℝ) :
    feasible (copies n p) (copies n c) = feasible (copies n p') (copies n b) ∧
    peak (copies n p) (copies n c) d = peak (copies n p') (copies n b) d ∧
    time (copies n p) (copies n c) a q = time (copies n p') (copies n b) a q := by
  have eq := signature_copies n same
  have fit := (signature_complete (copies_nonneg n hc) (copies_nonneg n hb)).mpr eq
  exact ⟨fit, peak_preserved (copies_nonneg n hc) (copies_nonneg n hb) fit d,
    time_preserved eq a q⟩

theorem group_commutes (n : ℕ) (p : I → Finset J) (hc : 0 ≤ c) :
    weight (groupedProfile (copies n p) (copies n c)) (groupedCapacity (copies n p) (copies n c)) =
    weight (copies n (groupedProfile p c)) (copies n (groupedCapacity p c)) := by
  rw [grouped_weights _ (copies_nonneg n hc)]
  funext B
  rw [weight_copies, weight_copies, grouped_weights p hc]

end Equivalence

/-- Common time and output maps preserve equality on the transported envelope. -/
theorem response_transport {U V O W : Type*} (P : U → V) (N : O → W) {a l r : ℝ}
    (ha : 0 < a) {S : Set U} {f g : U → ℝ → O} {f' g' : V → ℝ → W}
    (left : ∀ u ∈ S, f' (P u) = Scaling.transform N a (f u))
    (right : ∀ u ∈ S, g' (P u) = Scaling.transform N a (g u))
    (same : ∀ u ∈ S, Set.EqOn (f u) (g u) (Set.Icc l r)) :
    ∀ v ∈ P '' S, Set.EqOn (f' v) (g' v) (Set.Icc (l / a) (r / a)) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [left u hu, right u hu]
  exact fun _ ht => congrArg N (same u hu ((Scaling.mem_interval ha).mp ht))

section Examples
open Recovery.Example

theorem single_feasible {x m : ℝ} (hx : 0 ≤ x) :
    (fun _ => x) ∈ feasible port (fun _ => m) ↔ x ≤ m := by
  constructor
  · rintro ⟨f, route, cap⟩
    have eq : f () () = x := by simpa using route.volume ()
    simpa [load, eq] using cap ()
  · intro le
    exact ⟨fun _ _ => x, ⟨fun _ _ => hx, by simp [port], by simp⟩, fun _ => by simpa [load]⟩

/-- Two successful trials at the same demand do not identify a signature. -/
theorem one_trial :
    (fun _ => 1 / 2) ∈ feasible port (fun _ => 1) ∧
    (fun _ => 1 / 2) ∈ feasible port (fun _ => 2) ∧
    (fun _ => 3 / 2) ∉ feasible port (fun _ => 1) ∧
    (fun _ => 3 / 2) ∈ feasible port (fun _ => 2) := by
  rw [single_feasible (by norm_num), single_feasible (by norm_num),
    single_feasible (by norm_num), single_feasible (by norm_num)]
  norm_num

/-- Two unit resources can serve a total of two, but sending everything
to the first one violates its individual capacity. -/
theorem concentrated_policy :
    let p₂ := copies 2 port
    let c₂ := copies 2 (fun _ : Unit => (1 : ℝ))
    let d₂ := fun _ : Unit => (2 : ℝ)
    let f := fun (_ : Unit) (i : Fin 2 × Unit) => if i.1 = 0 then (2 : ℝ) else 0
    d₂ ∈ feasible p₂ c₂ ∧ Routing p₂ univ d₂ f ∧ ¬ load f ≤ c₂ := by
  intro p₂ c₂ d₂ f
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨g, route, cap⟩ :=
      (single_feasible (x := 1) (m := 1) zero_le_one).mpr le_rfl
    have fit : scaled 2 (fun _ => 1) ∈ feasible p₂ c₂ := by
      exact ⟨_, by simpa using copy_routing 2 route cap⟩
    have eq : scaled 2 (fun _ : Unit => 1) = d₂ := by
      funext j
      simp [scaled, d₂]
    exact eq ▸ fit
  · intro j i
    unfold f
    split <;> norm_num
  · simp [p₂, copies, port]
  · intro j
    norm_num [f, Fintype.sum_prod_type, Fin.sum_univ_two, d₂]
  · intro bound
    have h := bound (0, ())
    norm_num [load, f, c₂, copies] at h

end Examples
end TST.Replication
