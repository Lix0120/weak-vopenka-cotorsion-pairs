import WvpCpc.GBC.CornerCoordinates
import WvpCpc.GBC.PresheafMaps

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h)
noncomputable section
open scoped Classical
local notation "k" => TwoElementRing.coefficients N

def keyVector {C x : M} (mC : r C S) (mx : r x (F.obj C)) : Vector k (F.basis S) :=
  basisVector k (⟨h.opair C x,F.mem_basis.2 ⟨C,mC,x,mx,rfl⟩⟩ : Point (r:=r) (F.basis S))

def arrowMap (a : M) (ma : r a (injectiveCarrier h I S)) : Map k (F.basis S) (F.basis S) :=
  (Presheaf.linearization N F I S).B.op (ContractedMonoidRing.vector k (injectiveMonoid h I S) a ma)

theorem arrowMap_coded {a : M} (ma : r a (injectiveCarrier h I S)) : Coded k (arrowMap F N a ma) := (Presheaf.linearization N F I S).B.right _

theorem arrowMap_value {a : M} (ma : r a (injectiveCarrier h I S)) (v : Vector k (F.basis S)) :
    (arrowMap F N a ma v).1 = restrictVector (I:=I) (S:=S) (X:=(Presheaf.linearization N F I S).fields) N a v.1 :=
  ((Presheaf.linearization N F I S).B.value _ v).symm

theorem arrowMap_generator {a C x : M} (ma : r a (injectiveCarrier h I S)) (mC : r C S) (mx : r x (F.obj C)) :
    (arrowMap F N a ma (keyVector F N mC mx)).1=((F.pointed I S).elem k (F.act a (h.opair C x))) := by
  let P := F.pointed I S
  let i : Point (r:=r) P.basis := ⟨h.opair C x,F.mem_basis.2 ⟨C,mC,x,mx,rfl⟩⟩
  have m := ((P.nonzero _).1 i.2).1
  change ((Presheaf.linearization N F I S).B.op (ContractedMonoidRing.vector k (injectiveMonoid h I S) a ma) (basisVector k i)).1=_
  rw [← P.vector_basis k i m]
  exact congrArg Subtype.val ((Presheaf.linearization N F I S).on_action _ ma _ m)

variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
def projection {U : M} (hu : r U (smallSubsets h H I)) :=
  arrowMap F N (D.identityArrow U) ((D.stage_presentation sub gH).id_mem U hu)

theorem projection_basis {U C x : M} (hu : r U (smallSubsets h H I)) (mc : r C S) (mx : r x (F.obj C)) :
    D.projection F N sub gH hu (keyVector F N mc mx) = if C=D.rep U then keyVector F N mc mx else 0 := by
  let P := F.pointed I S
  have act := arrowMap_generator F N ((D.stage_presentation sub gH).id_mem _ hu) mc mx
  change (D.projection F N sub gH hu (keyVector F N mc mx)).1=P.elem k (F.act (Basis.ofArrow h (identity h (D.rep U))) (h.opair C x)) at act
  rw [F.act_arrow] at act
  simp only [identity,source_tag,target_tag,arrow_tag] at act
  by_cases e : C=D.rep U
  · subst C
    rw [if_pos rfl]
    rw [if_pos rfl,F.id (D.rep_graph sub hu) mx] at act
    have key := F.mem_basis.2 ⟨_,mc,_,mx,rfl⟩
    exact Subtype.ext (act.trans (if_neg ((P.nonzero _).1 key).2))
  · rw [if_neg e]
    rw [if_neg (Ne.symm e)] at act
    exact Subtype.ext (act.trans (if_pos rfl))

theorem arrowMap_delta {U V x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V)
    (mx : r x (F.obj (D.rep V))) : arrowMap F N (D.restrictionArrow U V) ((D.stage_presentation sub gH).res_mem U hu V hv uv)
      (D.deltaVector F k hv mx)=D.deltaVector F k hu (D.point_mem F sub gH hu hv uv mx) := by
  let P := F.pointed I S
  have act := arrowMap_generator F N ((D.stage_presentation sub gH).res_mem U hu V hv uv) (D.chart V hv).member mx
  have e : F.act (D.restrictionArrow U V) (h.opair (D.rep V) x)=h.opair (D.rep U) (D.point F U V x) := by
    change F.act (Basis.ofArrow h (tag h _ _ _)) _ = _
    simp only [F.act_arrow,target_tag,source_tag,arrow_tag,ite_true,point]
  change (arrowMap F N (D.restrictionArrow U V) _ (D.deltaVector F k hv mx)).1=P.elem k (F.act (D.restrictionArrow U V) (h.opair (D.rep V) x)) at act
  rw [e] at act
  have key := F.mem_basis.2 ⟨_,(D.chart U hu).member,_,D.point_mem F sub gH hu hv uv mx,rfl⟩
  exact Subtype.ext (act.trans (if_neg ((P.nonzero _).1 key).2))

def augmentationMap : Map k (F.basis S) ((Presheaf.terminal h).basis S) :=
  mapOfCode k (map_linear k ((Presheaf.augmentation F).basisMap_function sub))

theorem augmentationMap_coded : Coded k (augmentationMap F N sub) := coded_mapOfCode k _

theorem augmentationMap_basis {C x : M} (mc : r C S) (mx : r x (F.obj C)) :
    augmentationMap F N sub (keyVector F N mc mx)=keyVector (Presheaf.terminal h) N mc (show r h.emptySet ((Presheaf.terminal h).obj C) from h.mem_upair.2 (Or.inl rfl)) := by
  have m := F.mem_basis.2 ⟨_,mc,_,mx,rfl⟩
  apply Subtype.ext
  exact ((Presheaf.augmentation F).map_generator N sub m).trans
    (congrArg (FreeModule.basis k ((Presheaf.terminal h).basis S)) ((Presheaf.augmentation F).on_pair ..))

end
end Cotorsion.GBC.BoundedGraph.Charts
