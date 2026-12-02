import WvpCpc.GBC.SubgraphEvaluation
import WvpCpc.GBC.SubgraphUnions
import WvpCpc.GBC.MaximalSupport

namespace Cotorsion.GBC.InternalModule.PointedRightAction.Extension
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (k : Coefficients h) {S : MaterialMonoidWithZero h} {P : PointedRightAction S} (L : P.Extension k)

/-- The support of a restriction is contained in the image of the original support. -/
theorem support_act_cover {s v j : M} (hs : r s S.carrier) (hv : r v (coefficients k P.basis))
    (hj : r j (support k P.basis (L.actValue k s v))) :
    ∃ i, r i (support k P.basis v) ∧ P.act s i = j := by
  classical
  let a := ContractedMonoidRing.vector k S s hs
  let x : Vector k P.basis := ⟨v,hv⟩
  obtain ⟨f,ff,ev⟩ := L.B.right a
  have e : h.value f v = L.actValue k s v := (ev x).trans (L.B.value a x).symm
  obtain ⟨i,hi,m⟩ := mem_support_linear k ff x (e.symm ▸ hj)
  obtain ⟨mi,_⟩ := (mem_support k).1 hi
  let b : Point (r := r) P.basis := ⟨i,mi⟩
  have ic := ((P.nonzero i).1 mi).1
  have act : h.value f (FreeModule.basis k P.basis i) = P.elem k (P.act s i) := by
    change h.value f (basisVector k b).1 = _
    rw [ev,← P.vector_basis k b ic,L.on_action]
    rfl
  obtain ⟨mj,nz⟩ := (mem_support k).1 m
  rw [act] at nz
  refine ⟨i,hi,?_⟩
  by_contra ne
  by_cases z : P.act s i = P.zero
  · exact nz (by rw [elem,if_pos z]; exact constantMap_value h _ mj)
  · exact nz (by rw [elem,if_neg z,basis_val k mj,if_neg ne])

end Cotorsion.GBC.InternalModule.PointedRightAction.Extension

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h := h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)

include sub gH in
/-- In the inverse limit for a linearized presheaf, restriction is a bijection of
the supports above a stage of maximal support. -/
theorem stable_support (N : NaturalNumbers h) (F : Presheaf h) {p z : M}
    (ip : Injection h (h.product N.set I) I p) (Z : D.Compatible N F z) :
    let S₀ (U : M) := support (TwoElementRing.coefficients N) (F.basis S) (h.value z U)
    ∃ A, r A (smallSubsets h H I) ∧ ∀ U, r U (smallSubsets h H I) → SubsetOf r A U →
      ∀ V, r V (smallSubsets h H I) → SubsetOf r A V → SubsetOf r U V →
      ∃ f, Injection h (S₀ V) (S₀ U) f ∧ Surjection h (S₀ V) (S₀ U) f ∧
        ∀ x, r x (S₀ V) → h.value f x = F.act (D.restrictionArrow U V) x := by
  let k := TwoElementRing.coefficients N
  let P := F.pointed I S
  let L := Presheaf.linearization N F I S
  have empty : r h.emptySet (smallSubsets h H I) := (mem_smallSubsets h).2
    ⟨fun x hx => (h.not_mem_empty x hx).elim, h.identity h.emptySet,
      h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim),
      fun x hx => (h.not_mem_empty x hx).elim⟩
  exact exists_stable_support k ⟨_,empty⟩ (h.classMap_const (F.basis S)) ((h.classMap_const z).apply h h.classMap_id)
    (fun _ hu => h.value_mem Z.1 hu) (SubsetOf r) (smallSubsets_countably_directed N ip)
    (fun U V x => P.act (D.restrictionArrow U V) x)
    (fun U V => by simpa only [Function.comp_def,h.first_pair,h.second_pair,id_eq] using
      (((h.classMap_const (D.restrictionArrow U V)).pair h h.classMap_id).comp h P.act_class))
    (fun U hu V hv inc j hj => L.support_act_cover k ((D.stage_presentation sub gH).res_mem U hu V hv inc)
      (h.value_mem Z.1 hv) ((Z.2.2 U hu V hv inc).symm ▸ hj))

end Cotorsion.GBC.BoundedGraph.Charts
