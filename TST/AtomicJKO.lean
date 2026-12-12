module

public import TST.JKO
public import TST.FiniteJKO

@[expose] public section
noncomputable section
namespace TST.FiniteJKO
open Finset MeasureTheory GaussianModel GaussianFlow InformationTheory
open scoped ENNReal

variable {I X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : I → X) {p q r : I → ℝ}

def atoms (q : I → ℝ) : Measure X :=
  ∑ i, ENNReal.ofReal (q i) • Measure.dirac (x i)

theorem atom_mass (hx : Function.Injective x) (q : I → ℝ) (i : I) :
    atoms x q {x i} = ENNReal.ofReal (q i) := by
  classical
  rw [atoms, sum_apply, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro j _ hji
  simp [hx.eq_iff, hji]

omit [MeasurableSingletonClass X] in
theorem total_mass (hq : ∀ i, 0 ≤ q i) :
    atoms x q Set.univ = ENNReal.ofReal (∑ i, q i) := by
  rw [atoms, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i)]
  simp

omit [MeasurableSingletonClass X] in
theorem probability (hq : q ∈ simplex I) : IsProbabilityMeasure (atoms x q) :=
  ⟨by rw [total_mass x hq.1, hq.2, ENNReal.ofReal_one]⟩

theorem atoms_injective (hx : Function.Injective x) (hp : p ∈ simplex I)
    (hq : q ∈ simplex I) (same : atoms x p = atoms x q) : p = q := by
  funext i
  have eq := congrArg (fun μ : Measure X => (μ {x i}).toReal) same
  simpa only [atom_mass x hx, ENNReal.toReal_ofReal (hp.1 _),
    ENNReal.toReal_ofReal (hq.1 _)] using eq

theorem supported (q : I → ℝ) : ∀ᵐ z ∂atoms x q, z ∈ Set.range x := by
  rw [ae_iff, atoms, sum_apply]
  exact sum_eq_zero fun i _ => by simp [Measure.dirac_apply]

theorem represent (hx : Function.Injective x) {μ : Measure X} [IsProbabilityMeasure μ]
    (supp : ∀ᵐ z ∂μ, z ∈ Set.range x) : ∃ q ∈ simplex I, atoms x q = μ := by
  classical
  let w (i : I) := (μ {x i}).toReal
  have nn (i : I) : 0 ≤ w i := ENNReal.toReal_nonneg
  have eq : atoms x w = μ := by
    have mem : ∀ᵐ z ∂μ, z ∈ univ.image x := by simpa using supp
    have h := Measure.ae_mem_finset_iff.mp mem
    rw [sum_image hx.injOn] at h
    simpa only [atoms, w, ENNReal.ofReal_toReal (measure_ne_top μ _)] using h.symm
  have mass := total_mass x nn
  rw [eq, measure_univ] at mass
  have sum := congrArg ENNReal.toReal mass.symm
  exact ⟨w, ⟨nn, by simpa only [ENNReal.toReal_ofReal (sum_nonneg (fun i _ => nn i)),
    ENNReal.toReal_one] using sum⟩, eq⟩

def pairs (ij : I × I) := (x ij.1, x ij.2)

theorem fst_atoms {γ : Plan I} (hγ : γ ∈ simplex (I × I)) :
    (atoms (pairs x) γ).map Prod.fst = atoms x (row γ) := by
  rw [atoms, Measure.map_finset_sum measurable_fst.aemeasurable, Fintype.sum_prod_type, atoms]
  refine sum_congr rfl fun i _ => ?_
  rw [row, ENNReal.ofReal_sum_of_nonneg (fun j _ => hγ.1 (i,j)), sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac]
  rfl

theorem snd_atoms {γ : Plan I} (hγ : γ ∈ simplex (I × I)) :
    (atoms (pairs x) γ).map Prod.snd = atoms x (col γ) := by
  rw [atoms, Measure.map_finset_sum measurable_snd.aemeasurable, Fintype.sum_prod_type_right, atoms]
  refine sum_congr rfl fun j _ => ?_
  rw [col, ENNReal.ofReal_sum_of_nonneg (fun i _ => hγ.1 (i,j)), sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]
  rfl

theorem col_mem {γ : Plan I} (hγ : γ ∈ simplex (I × I)) : col γ ∈ simplex I :=
  ⟨fun j => sum_nonneg fun i _ => hγ.1 (i,j), (Fintype.sum_prod_type_right γ).symm.trans hγ.2⟩

theorem absolute_continuity (hx : Function.Injective x) (q : I → ℝ)
    (pos : ∀ i, 0 < p i) : atoms x q ≪ atoms x p := by
  intro s hs
  rw [atoms, sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have hi : x i ∉ s := by
    intro mem
    have le := measure_mono (μ := atoms x p) (Set.singleton_subset_iff.mpr mem)
    rw [atom_mass x hx, hs] at le
    exact (ENNReal.ofReal_pos.mpr (pos i)).not_ge le
  simp [Measure.dirac_apply, hi]

/-- On distinct atoms the Radon–Nikodym derivative is the mass ratio,
including zero numerator. -/
theorem atomic_kl (hx : Function.Injective x) (hq : q ∈ simplex I) (hp : p ∈ simplex I)
    (pos : ∀ i, 0 < p i) :
    klDiv (atoms x q) (atoms x p) = ENNReal.ofReal (Experiment.klSum q p) := by
  have probQ := probability x hq
  have probP := probability x hp
  have ac := absolute_continuity x hx q pos
  have ratio (i : I) : ((atoms x q).rnDeriv (atoms x p) (x i)).toReal = q i / p i := by
    have eq := Measure.setLIntegral_rnDeriv ac {x i}
    rw [lintegral_singleton, atom_mass x hx, atom_mass x hx] at eq
    apply (eq_div_iff (pos i).ne').mpr
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq.1 i),
      ENNReal.toReal_ofReal (hp.1 i)] using congrArg ENNReal.toReal eq
  have kl : Experiment.klSum q p = ∑ i, p i * klFun (q i / p i) := by
    have term (i : I) : p i * klFun (q i / p i) =
        q i * Real.log (q i / p i) + p i - q i := by
      rw [klFun_apply, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ (pos i).ne', mul_one]
    simp_rw [term]
    rw [sum_sub_distrib, sum_add_distrib, hp.2, hq.2, add_sub_cancel_right]
    rfl
  rw [klDiv_eq_lintegral_klFun_of_ac ac, kl, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hp.1 i) (klFun_nonneg (div_nonneg (hq.1 i) (hp.1 i))))]
  have formula (f : X → ℝ≥0∞) :
      ∫⁻ z, f z ∂atoms x p = ∑ i, ENNReal.ofReal (p i) * f (x i) := by
    rw [atoms, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [formula]
  exact sum_congr rfl fun i _ => by rw [ratio, ENNReal.ofReal_mul (hp.1 i)]

section Transport
variable {d : ℕ} (u : I → Space d) (G : Matrix (Fin d) (Fin d) ℝ)

def matrixCost (ij : I × I) := quad G (u ij.1 - u ij.2)

theorem coupling_plan (hu : Function.Injective u) (hq : q ∈ simplex I) (hr : r ∈ simplex I)
    (π : Langevin.Coupling (atoms u q) (atoms u r)) :
    ∃ γ ∈ couplings q r, atoms (pairs u) γ = π.law := by
  have := probability u hq
  have law : IsProbabilityMeasure π.law := by
    apply (Measure.isProbabilityMeasure_map_iff (f := Prod.fst) measurable_fst.aemeasurable).mp
    rw [π.fst]
    infer_instance
  have supp : ∀ᵐ z ∂π.law, z ∈ Set.range (pairs u) := by
    have fst : ∀ᵐ z ∂π.law.map Prod.fst, z ∈ Set.range u := by rw [π.fst]; exact supported u q
    have snd : ∀ᵐ z ∂π.law.map Prod.snd, z ∈ Set.range u := by rw [π.snd]; exact supported u r
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable fst,
      ae_of_ae_map measurable_snd.aemeasurable snd] with z hz hz'
    obtain ⟨i, hi⟩ := hz
    obtain ⟨j, hj⟩ := hz'
    exact ⟨(i,j), Prod.ext hi hj⟩
  have inj : Function.Injective (pairs u) := fun _ _ h =>
    Prod.ext (hu (congrArg Prod.fst h)) (hu (congrArg Prod.snd h))
  obtain ⟨γ, hγ, eq⟩ := represent _ inj supp
  refine ⟨γ, ⟨⟨hγ, atoms_injective u hu (col_mem hγ) hr ?_⟩,
    atoms_injective u hu (row_mem hγ) hq ?_⟩, eq⟩
  · rw [← snd_atoms u hγ, eq, π.snd]
  · rw [← fst_atoms u hγ, eq, π.fst]

omit [Fintype I] in
theorem matrixCost_nonneg (hg : G.PosSemidef) (ij : I × I) :
    0 ≤ matrixCost u G ij := Transport.quad_nonneg G hg _

theorem plan_cost (hg : G.PosSemidef) {γ : Plan I} (hγ : γ ∈ simplex (I × I)) :
    (∫⁻ z, ENNReal.ofReal (quad G (z.1 - z.2)) ∂atoms (pairs u) γ) =
      ENNReal.ofReal (expense (matrixCost u G) γ) := by
  rw [atoms, lintegral_finsetSum_measure, expense, ENNReal.ofReal_sum_of_nonneg
    (fun ij _ => mul_nonneg (hγ.1 ij) (matrixCost_nonneg u G hg ij))]
  refine sum_congr rfl fun ij _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (hγ.1 ij)]
  rfl

/-- The matrix infimum equals the infimum over all measure couplings. -/
theorem atomic_transport (hu : Function.Injective u) (hg : G.PosSemidef)
    (hq : q ∈ simplex I) (hr : r ∈ simplex I) :
    Transport.squared G (atoms u q) (atoms u r) =
      ENNReal.ofReal (transport (matrixCost u G) r q) := by
  obtain ⟨γ, hγ, eq, low⟩ := optimal_plan (matrixCost u G) hq hr
  unfold Transport.squared
  apply le_antisymm
  · let π : Langevin.Coupling (atoms u q) (atoms u r) :=
      ⟨atoms (pairs u) γ, by rw [fst_atoms u hγ.1.1, show row γ = q from hγ.2],
        by rw [snd_atoms u hγ.1.1, show col γ = r from hγ.1.2]⟩
    exact (iInf_le _ π).trans_eq ((plan_cost u G hg hγ.1.1).trans (congrArg ENNReal.ofReal eq))
  · refine le_iInf fun π => ?_
    obtain ⟨η, hη, rep⟩ := coupling_plan u hu hq hr π
    rw [← rep, plan_cost u G hg hη.1.1]
    exact ENNReal.ofReal_le_ofReal (low η hη)

variable {h : ℝ}

theorem transport_nonneg (hg : G.PosSemidef) (hq : q ∈ simplex I) (hr : r ∈ simplex I) :
    0 ≤ transport (matrixCost u G) r q := by
  obtain ⟨γ, hγ, eq, _⟩ := optimal_plan (matrixCost u G) hq hr
  rw [← eq]
  exact sum_nonneg fun ij _ => mul_nonneg (hγ.1.1.1 ij) (matrixCost_nonneg u G hg ij)

private theorem kl_nonneg (hp : p ∈ simplex I) (pos : ∀ i, 0 < p i) (hq : q ∈ simplex I) :
    0 ≤ Experiment.klSum q p :=
  (Experiment.gibbs q p hq.1 hp.1 hq.2 hp.2 (fun i hi => ((pos i).ne' hi).elim)).1

theorem objective_nonneg (hg : G.PosSemidef) (hp : p ∈ simplex I) (pos : ∀ i, 0 < p i)
    (hr : r ∈ simplex I) (hq : q ∈ simplex I) (hh : 0 < h) :
    0 ≤ objective (matrixCost u G) p r h q :=
  add_nonneg (kl_nonneg hp pos hq) (div_nonneg (transport_nonneg u G hg hq hr) (by positivity))

def measureObjective (p r : I → ℝ) (h : ℝ) :=
  JKO.objective (fun ν => klDiv ν (atoms u p)) (Transport.squared G) h (atoms u r)

theorem atomic_objective (hu : Function.Injective u) (hg : G.PosSemidef)
    (hp : p ∈ simplex I) (pos : ∀ i, 0 < p i) (hr : r ∈ simplex I)
    (hq : q ∈ simplex I) (hh : 0 < h) :
    measureObjective u G p r h (atoms u q) =
      ENNReal.ofReal (objective (matrixCost u G) p r h q) := by
  have kl := kl_nonneg hp pos hq
  have cost := transport_nonneg u G hg hq hr
  rw [measureObjective, JKO.objective, atomic_kl u hu hq hp pos,
    atomic_transport u G hu hg hq hr, objective, ENNReal.ofReal_add kl (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Theorem 22.4 for the same measure-level objective used in 22.3. -/
theorem unique_atomic_step (hu : Function.Injective u) (hg : G.PosDef)
    (hp : p ∈ simplex I) (pos : ∀ i, 0 < p i) (hr : r ∈ simplex I) (hh : 0 < h) :
    ∃! ν, ν ∈ atoms u '' simplex I ∧
      IsMinOn (measureObjective u G p r h) (atoms u '' simplex I) ν := by
  have iffMin (q : I → ℝ) (hq : q ∈ simplex I) :
      IsMinOn (measureObjective u G p r h) (atoms u '' simplex I) (atoms u q) ↔
      IsMinOn (objective (matrixCost u G) p r h) (simplex I) q := by
    have eq := atomic_objective u G hu hg.posSemidef hp pos hr hq hh
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro best w hw
      have le := best _ (Set.mem_image_of_mem (atoms u) hw)
      rw [eq, atomic_objective u G hu hg.posSemidef hp pos hr hw hh] at le
      exact (ENNReal.ofReal_le_ofReal_iff
        (objective_nonneg u G hg.posSemidef hp pos hr hw hh)).mp le
    · rintro best _ ⟨w, hw, rfl⟩
      rw [eq, atomic_objective u G hu hg.posSemidef hp pos hr hw hh]
      exact ENNReal.ofReal_le_ofReal (best w hw)
  obtain ⟨q, ⟨hq, best⟩, uniq⟩ := unique_step (matrixCost u G) pos hr hh
  refine ⟨atoms u q, ⟨Set.mem_image_of_mem _ hq, (iffMin q hq).mpr best⟩, ?_⟩
  rintro _ ⟨⟨w, hw, rfl⟩, hwbest⟩
  exact congrArg (atoms u) (uniq w ⟨hw, (iffMin w hw).mp hwbest⟩)

end Transport
end TST.FiniteJKO
