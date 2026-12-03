module

public import TST.StatisticalGeometry

@[expose] public section
namespace TST.RelayExample

/-- Une relève sans réparation, en deux transitions successives.
Les charges et les marges disponibles sont mesurées dans la même unité.
Un contact exact avec la capacité est toléré. -/
structure Network where
  marginA : ℝ
  reserveB : ℝ
  transferred : ℝ
  margin_nonneg : 0 ≤ marginA
  reserve_nonneg : 0 ≤ reserveB
  transfer_nonneg : 0 ≤ transferred

structure State where
  onlineA : Bool
  onlineB : Bool
  pending : ℝ

def initial : State := ⟨true,true,0⟩

/-- Le choc fait tomber A lorsque sa marge est dépassée. Sa charge
de service est alors mise en attente chez B pour le pas suivant. -/
noncomputable def shock (g : Network) (load : ℝ) (s : State) : State :=
  if s.onlineA && decide (g.marginA < load) then
    ⟨false,s.onlineB,s.pending + g.transferred⟩ else s

noncomputable def relay (g : Network) (s : State) : State :=
  ⟨s.onlineA,s.onlineB && decide (s.pending ≤ g.reserveB),0⟩

def served (s : State) := s.onlineA || s.onlineB

/-- C perd ses deux fournisseurs exactement quand les deux marges sont dépassées. -/
theorem service_lost (g : Network) (load : ℝ) :
    served (relay g (shock g load initial)) = false ↔
      g.marginA < load ∧ g.reserveB < g.transferred := by
  by_cases h : g.marginA < load <;> simp [served,relay,shock,initial,h]

theorem minimum_reserve (g : Network) (load : ℝ) (h : g.marginA < load) :
    served (relay g (shock g load initial)) = true ↔ g.transferred ≤ g.reserveB := by
  simp [served,relay,shock,initial,h]

/-- Une borne de charge issue d'une garde suffit à exclure le premier
déclenchement. La garde peut dépendre de toutes les coordonnées. -/
theorem guard_protects_service {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : E ≃L[ℝ] E)
    (self : ∀ u v, inner ℝ (S u) v = inner ℝ u (S v)) (a x : E) (g : Network)
    (budget : Real.sqrt (‖S.symm x‖^2 * inner ℝ a (S (S a))) ≤ g.marginA) :
    served (relay g (shock g |inner ℝ a x| initial)) = true := by
  have safe := (StatisticalGeometry.linear_guard S self a x).1.trans budget
  simp [served,relay,shock,initial,not_lt.mpr safe]
end TST.RelayExample
