import WvpCpc.GBC.HullForcingOrder
import WvpCpc.GBC.ForcingApproximation

namespace Cotorsion.GBC
open Set Wilson
open InverseSystem.Material (Expr)
universe u v
variable {M : Type u} {C : Type v} {r : M → M → Prop} {classes : Set (Set M)}

namespace ForcingOrder
namespace PIDSyntax
open SetFormula
private abbrev v := Expr.var (A := ℕ)

private def compatible : SetFormula 0 := exIn 4 (v 0)
  ((.mem (.pair (v 4) (v 2)) (v 1) : SetFormula 0).conj (.mem (.pair (v 4) (v 3)) (v 1)))

private theorem compatible_iff (h : Model r classes) (ρ : ℕ → M) :
    compatible.interpret h Fin.elim0 ρ ↔ ∃ s, r s (ρ 0) ∧
      r (h.opair s (ρ 2)) (ρ 1) ∧ r (h.opair s (ρ 3)) (ρ 1) := by
  simp [compatible,exIn,interpret,SetTerm.interpret,Function.update]

def squareAntichain : SetFormula 0 :=
  let pair (a b : ℕ) := Expr.pair (v a) (v b)
  let comp (a b : ℕ) := compatible.call [v 0,v 1,v a,v b]
  .all 3 (.all 4 (.all 5 (.all 6 ((.mem (pair 3 4) (v 2) : SetFormula 0).imp
    ((.mem (pair 5 6) (v 2) : SetFormula 0).imp
      ((comp 3 5).imp ((comp 4 6).imp (.eq (pair 3 4) (pair 5 6)))))))))

theorem squareAntichain_iff {h : Model r classes} (P : ForcingOrder h) (ρ : ℕ → M)
    (hc : ρ 0=P.carrier) (ho : ρ 1=P.order) (typed : SubsetOf r (ρ 2) (h.product P.carrier P.carrier)) :
    squareAntichain.interpret h Fin.elim0 ρ ↔
      Antichain.IsAntichain (r:=r) P.ProductCompatible (ρ 2) := by
  simp only [squareAntichain,interpret,interpret_call,compatible_iff,SetTerm.interpret]
  simp [Function.update,SetTerm.interpret,hc,ho]
  constructor
  · intro ac x mx y my compat
    obtain ⟨a,_,b,_,rfl⟩ := h.mem_product.1 (typed _ mx)
    obtain ⟨d,_,e,_,rfl⟩ := h.mem_product.1 (typed _ my)
    simp only [ProductCompatible,h.first_pair,h.second_pair] at compat
    obtain ⟨⟨s,ms,sa,sd⟩,⟨t,mt,tb,te⟩⟩ := compat
    exact ac a b d e mx my s ms sa sd t mt tb te
  · intro ac a b d e mx my s ms sa sd t mt tb te
    have c₁ : P.Compatible a d := ⟨s,ms,sa,sd⟩
    have c₂ : P.Compatible b e := ⟨t,mt,tb,te⟩
    exact ac _ mx _ my (by simpa only [ProductCompatible,h.first_pair,h.second_pair] using And.intro c₁ c₂)

end PIDSyntax
end ForcingOrder

namespace ClassHull.IsElementary
variable {c : C → Set M} {T : ClassHull M C} (E : T.IsElementary r c)
variable {d : Set (Set T.sets)} (w : Model (T.mem r) d) (h : Model r classes)
include E

theorem cardinalLE (x y : T.sets) : CardLE w x y ↔ CardLE h x.1 y.1 := by
  have tr := E.pureSetFormula w h ForcingOrder.PIDSyntax.cardinalLE ![x,y]
  rwa [ForcingOrder.PIDSyntax.cardinalLE_iff,ForcingOrder.PIDSyntax.cardinalLE_iff] at tr

theorem squareCC (P : ForcingOrder h) (pc : P.carrier ∈ T.sets) (po : P.order ∈ T.sets)
    (κ : T.sets) (cc : P.SquareCC κ.1) : (E.restrictOrder w P pc po).SquareCC κ := by
  let Q := E.restrictOrder w P pc po
  intro A typed ac
  have typed' := (E.subset A (w.product Q.carrier Q.carrier)).1 typed
  rw [E.product w h] at typed'
  have tr := E.pureSetFormula w h ForcingOrder.PIDSyntax.squareAntichain ![Q.carrier,Q.order,A]
  have ac' := (ForcingOrder.PIDSyntax.squareAntichain_iff P _ rfl rfl typed').1
    (tr.1 ((ForcingOrder.PIDSyntax.squareAntichain_iff Q _ rfl rfl typed).2 ac))
  exact (E.cardinalLE w h A κ).2 (cc A.1 typed' ac')

end ClassHull.IsElementary
end Cotorsion.GBC
