module

public import TST.ContractionError
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

@[expose] public section
namespace TST.SignatureInformation
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open InformationTheory
variable {Y Z T : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]

/-- 11.2. Information mutuelle définie par divergence à la loi produit. -/
theorem processing (P : Measure (Y × Z)) [IsProbabilityMeasure P] (f : Z → T)
    (hf : Measurable f) :
    klDiv (P.map (Prod.map id f)) ((P.map Prod.fst).prod ((P.map Prod.snd).map f)) ≤
      klDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  have eq := Measure.map_prod_map (P.map Prod.fst) (P.map Prod.snd) measurable_id hf
  rw [Measure.map_id] at eq
  rw [eq]
  exact klDiv_map_le _ _ (measurable_id.prodMap hf)

/-- Q z est la loi conditionnelle de Y sachant Z=z. La loi de T y est
ponctuelle, donc la loi jointe conditionnelle est le produit. -/
theorem conditional (P : Measure Z) (Q : Z → Measure Y) (f : Z → T)
    [∀ z, IsProbabilityMeasure (Q z)] [MeasurableSingletonClass T] :
    (∫⁻ z, klDiv ((Q z).map (fun y => (y,f z))) ((Q z).prod (Measure.dirac (f z))) ∂P) = 0 := by
  simp [Measure.prod_dirac]

end TST.SignatureInformation
