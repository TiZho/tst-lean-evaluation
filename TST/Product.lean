module

public import TST.Refinement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace TST.Product

open PartialObservation Refinement
variable {K I : Type*} {A B U V : K → Type*}

/-- Horloge commune, actions combinables et transitions indépendantes. -/
def system (S : ∀ k, System (A k) (U k)) : System (∀ k, A k) (∀ k, U k) where
  allowed a u := ∀ k, (S k).allowed (a k) (u k)
  step a u y := ∀ k, (S k).step (a k) (u k) (y k)
  nonblocking a u allowed :=
    ⟨fun k => ((S k).nonblocking (a k) (u k) (allowed k)).choose,
      fun k => ((S k).nonblocking (a k) (u k) (allowed k)).choose_spec⟩

variable {S : ∀ k, System (A k) (U k)} {T : ∀ k, System (B k) (V k)}
    {R : ∀ k, A k → B k → Prop}

/-- Théorème 39.4. Un tuple de témoins locaux est un témoin conjoint sous la
loi produit. La propriété jointe conserve les coûts de chaque composant. -/
theorem synchronous_local {good : ∀ k, A k → U k → A k → B k → V k → B k → Prop}
    (localCert : ∀ k, Local (S k) (T k) (R k) (good k)) :
    Local (system S) (system T) (fun a b => ∀ k, R k (a k) (b k))
      (fun a u y b v z => ∀ k, good k (a k) (u k) (y k) (b k) (v k) (z k)) := by
  intro a b related u allowed
  have action k := localCert k (a k) (b k) (related k) (u k) (allowed k)
  refine ⟨fun k => (action k).choose, fun k => (action k).choose_spec.1, ?_⟩
  intro z step
  have next k := (action k).choose_spec.2 (z k) (step k)
  exact ⟨fun k => (next k).choose, fun k => (next k).choose_spec.1,
    fun k => (next k).choose_spec.2.1, fun k => (next k).choose_spec.2.2⟩

theorem synchronous_cost [Fintype K] (ca : ∀ k, Charge (A k) (U k) I)
    (cb : ∀ k, Charge (B k) (V k) I)
    (cert : ∀ k, Local (S k) (T k) (R k) (fun a u y b v z => ∀ i, cb k b v z i ≤ ca k a u y i)) :
    Local (system S) (system T) (fun a b => ∀ k, R k (a k) (b k))
      (fun a u y b v z => ∀ i, (∑ k, cb k (b k) (v k) (z k) i) ≤
        ∑ k, ca k (a k) (u k) (y k) i) := by
  intro a b rel u hu
  obtain ⟨v,hv,next⟩ := synchronous_local cert a b rel u hu
  refine ⟨v,hv, fun z hz => ?_⟩
  obtain ⟨y,step,pair,cost⟩ := next z hz
  exact ⟨y,step,pair,fun i => Finset.sum_le_sum fun k _ => cost k i⟩

/-- Transfert de la politique jointe au même horizon dans tous les composants.
Il n'est pas nécessaire que la politique source elle-même se factorise. -/
theorem synchronous_transfer {good : ∀ k, A k → U k → A k → B k → V k → B k → Prop}
    (cert : ∀ k, Local (S k) (T k) (R k) (good k))
    {safeA goalA : ∀ k, A k → Prop} {safeB goalB : ∀ k, B k → Prop}
    (hs : ∀ k a b, R k a b → safeA k a → safeB k b)
    (ht : ∀ k a b, R k a b → goalA k a → goalB k b)
    {a b} (related : ∀ k, R k (a k) (b k)) {n}
    (p : Policy (∀ k, A k) (∀ k, U k) n)
    (win : Wins (system S) id (fun x => ∀ k, safeA k (x k)) (fun x => ∀ k, goalA k (x k)) p a) :
    ∃ q : Policy (∀ k, B k) (∀ k, V k) n, Wins (system T) id (fun x => ∀ k, safeB k (x k)) (fun x => ∀ k, goalB k (x k)) q b := by
  obtain ⟨q,winB,_⟩ := causal_transfer (synchronous_local cert)
    (safeA := fun x => ∀ k, safeA k (x k)) (safeB := fun x => ∀ k, safeB k (x k))
    (targetA := fun x => ∀ k, goalA k (x k)) (targetB := fun x => ∀ k, goalB k (x k))
    (fun x y rel ok k => hs k (x k) (y k) (rel k) (ok k))
    (fun x y rel ok k => ht k (x k) (y k) (rel k) (ok k)) p related win
  exact ⟨q,winB⟩

end TST.Product
