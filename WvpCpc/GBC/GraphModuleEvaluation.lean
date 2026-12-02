import WvpCpc.GBC.SubgraphEvaluation
import WvpCpc.GBC.ArbitraryEvaluation

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
variable (N : NaturalNumbers h) {X : Fields M} (B : RightModule h (twoElementAlgebra N I S).fields X)
noncomputable section

def restrictVector (a x : M) := h.bin (X 3) (ContractedMonoidRing.elem (TwoElementRing.coefficients N) (injectiveMonoid h I S) a) x

/-- The compatible families xᵤ ∈ X idᵤ with xᵥ|U = xᵤ for U ⊆ V. -/
def CompatibleModule (z : M) := IsFunction r (smallSubsets h H I) (X 0) z ∧
  (∀ U, r U (smallSubsets h H I) → restrictVector (I:=I) (S:=S) (X:=X) N (D.identityArrow U) (h.value z U)=h.value z U) ∧
  ∀ U, r U (smallSubsets h H I) → ∀ V, r V (smallSubsets h H I) → SubsetOf r U V →
    restrictVector (I:=I) (S:=S) (X:=X) N (D.restrictionArrow U V) (h.value z V)=h.value z U

theorem compatibleModule_iff {z : M} : D.CompatibleModule (X:=X) N z ↔
    (D.stage_presentation sub gH).ModuleSection (TwoElementRing.coefficients N) X z :=
  ⟨fun ⟨ff,fix,res⟩ => ⟨ff,fix,res⟩,fun s => ⟨s.func,s.fixed,s.restrict⟩⟩

include sub B in
/-- The evaluation bijection of §2 for every internal right Rκ-module X. -/
theorem moduleEvaluation :
    let R := (twoElementAlgebra N I S).fields 0
    let G := Presheaf.injections (h:=h) H gH
    let L := Presheaf.linearization N G I S
    ∃ Z e, (∀ z, r z Z ↔ D.CompatibleModule (X:=X) N z) ∧
      Injection h (homs (h:=h) R L.fields X) Z e ∧ Surjection h (homs (h:=h) R L.fields X) Z e ∧
      ∀ f, Linear h R L.fields X f → ∀ U, r U (smallSubsets h H I) →
        h.value (h.value e f) U = h.value f (FreeModule.basis (TwoElementRing.coefficients N) (G.basis S) (D.inclusionKey U)) := by
  let G := Presheaf.injections (h:=h) H gH
  let P := G.pointed I S
  let A := D.stage_presentation sub gH
  obtain ⟨Z,e,mem,inj,sur,ev⟩ := A.module_evaluation N (Presheaf.linearization N G I S) (twoElementAlgebra N I S) B
  exact ⟨Z,e,fun z => (mem z).trans (D.compatibleModule_iff sub gH N).symm,inj,sur,fun f hf U hu =>
    (ev _ hf U hu).trans (congrArg (h.value f) (if_neg ((P.nonzero _).1 (D.inclusionKey_mem sub gH hu)).2))⟩

include sub B in
theorem existsUnique_from_compatible {z : M} (Z : D.CompatibleModule (X:=X) N z) :
    let G := Presheaf.injections (h:=h) H gH
    let L := Presheaf.linearization N G I S
    ∃! f, Linear h ((twoElementAlgebra N I S).fields 0) L.fields X f ∧
      ∀ U, r U (smallSubsets h H I) →
        h.value f (FreeModule.basis (TwoElementRing.coefficients N) (G.basis S) (D.inclusionKey U))=h.value z U := by
  obtain ⟨V,e,mem,inj,sur,ev⟩ := D.moduleEvaluation sub gH N B
  obtain ⟨f,mf,ef⟩ := sur.onto _ ((mem z).2 Z)
  have lf := mem_homs.1 mf
  have eqU := fun U hu => (ev f lf U hu).symm.trans (congrArg (fun u => h.value u U) ef)
  refine ⟨f,⟨lf,eqU⟩,?_⟩
  rintro g ⟨lg,eg⟩
  apply inj.inj _ (mem_homs.2 lg) _ mf
  have ge := (mem _).1 (h.value_mem inj.func (mem_homs.2 lg))
  have fe := (mem _).1 (h.value_mem inj.func mf)
  exact h.function_ext ge.1 fe.1 (fun U hu => (ev _ lg U hu).trans ((eg U hu).trans ((eqU U hu).symm.trans (ev f lf U hu).symm)))

end
end Cotorsion.GBC.BoundedGraph.Charts
