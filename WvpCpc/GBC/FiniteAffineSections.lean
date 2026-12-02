import WvpCpc.GBC.FiniteInverseLimit
import WvpCpc.GBC.AffineFiberSections
import WvpCpc.GBC.SupportSections
import WvpCpc.GBC.SubgraphTails

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (N : NaturalNumbers h)
variable {E K : Fields M} {j q : M}
noncomputable section

theorem restrictVector_class {U V x : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) (cx : h.ClassMap x) :
    h.ClassMap (fun a => restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow (U a) (V a)) (x a)) :=
  ((h.classMap_const (E 3)).apply h ((D.restrictionArrow_class cu cv).comp h
    (ContractedMonoidRing.elem_class (TwoElementRing.coefficients N) (injectiveMonoid h I S)))).apply h cx

variable (mE : RightModule h (twoElementAlgebra N I S).fields E)

include sub gH mE in
theorem restrictVector_comp {U V W x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I))
    (hw : r W (smallSubsets h H I)) (uv : SubsetOf r U V) (vw : SubsetOf r V W) (mx : r x (E 0)) :
    restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V)
      (restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow V W) x)=
    restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U W) x := by
  let A := D.stage_presentation sub gH
  let F := mE.points (TwoElementRing.coefficients N) (twoElementAlgebra N I S)
  apply (F.mul_act (A.res_mem _ hv _ hw vw) (A.res_mem _ hu _ hv uv) mx).symm.trans
  apply congrArg (fun a => F.act a x)
  change Basis.mul h (Basis.ofArrow h _) (Basis.ofArrow h _) = Basis.ofArrow h _
  simp only [Basis.mul_arrows,comp,source_tag,target_tag,arrow_tag,ite_true,D.factor_chain hu hv hw uv vw]

include sub gH mE in
/-- The finite nonempty subsets Pᵤ of the affine fibers in the proof of the claim give a compatible family of lifts. -/
theorem fiberFamily_of_finite {p : M} (ip : Injection h (h.product N.set I) I p) {P : M → M} (cp : h.ClassMap P)
    (inside : ∀ U, r U (smallSubsets h H I) → SubsetOf r (P U) (D.fiber gH N E q U))
    (nonempty : ∀ U, r U (smallSubsets h H I) → ∃ x, r x (P U))
    (finite : ∀ U, r U (smallSubsets h H I) → ∃ n, N.HasSize (P U) n)
    (res : ∀ U, r U (smallSubsets h H I) → ∀ V, r V (smallSubsets h H I) → SubsetOf r U V → ∀ x, r x (P V) →
      r (restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) x) (P U)) :
    ∃ z, D.FiberFamily gH N E q z ∧ ∀ U, r U (smallSubsets h H I) → r (h.value z U) (P U) := by
  have empty : r h.emptySet (smallSubsets h H I) := (mem_smallSubsets h).2
    ⟨fun x hx => (h.not_mem_empty x hx).elim,h.identity h.emptySet,
      h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim),
      fun x hx => (h.not_mem_empty x hx).elim⟩
  have upper (U : M) (hu : r U (smallSubsets h H I)) (V : M) (hv : r V (smallSubsets h H I)) :=
    unionPair_small N ip hu hv
  let pull := fun U V => restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V)
  have cf : h.ClassMap (fun t => pull (h.first (h.first t)) (h.second (h.first t)) (h.second t)) :=
    D.restrictVector_class N (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second
  obtain ⟨z,ff,mz,rz⟩ := DirectedSet.finite_inverse_limit N ⟨_,empty⟩ (fun U hu V hv => ⟨_,upper _ hu _ hv,
    fun _ m => h.mem_unionPair.2 (Or.inl m),fun _ m => h.mem_unionPair.2 (Or.inr m)⟩) cp cf nonempty
    (fun U hu => by obtain ⟨n,hn,e,_,sur⟩ := finite U hu;exact ⟨n,hn,e,sur⟩) res
    (fun _ hu _ hv _ hw uv vw x mx => D.restrictVector_comp sub gH N mE hu hv hw uv vw ((D.mem_fiber gH N).1 (inside _ hw x mx)).1)
  have t (U : M) (hu : r U (smallSubsets h H I)) := inside U hu _ (mz U hu)
  exact ⟨z,⟨h.IsFunction_of_values ff (fun U hu => ((D.mem_fiber gH N).1 (t U hu)).1),t,rz⟩,mz⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
