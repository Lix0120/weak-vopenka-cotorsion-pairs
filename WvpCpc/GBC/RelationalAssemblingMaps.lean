import WvpCpc.GBC.RelationalFreeCoordinates

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf)
noncomputable section
open scoped Classical
local notation "k" => TwoElementRing.coefficients N

def keyVector {C x : M} (mC : r C D.C.objects) (mx : r x (F.obj C)) : Vector k (F.basis D.C.objects) :=
  basisVector k (⟨h.opair C x,F.mem_basis.2 ⟨C,mC,x,mx,rfl⟩⟩ : Point (r:=r) (F.basis D.C.objects))

def arrowMap (a : M) (ma : r a (D.C.carrier)) : Map k (F.basis D.C.objects) (F.basis D.C.objects) :=
  (F.linearization D.C).B.op (ContractedMonoidRing.vector k (D.C.monoid) a ma)

theorem arrowMap_coded {a : M} (ma : r a (D.C.carrier)) : Coded k (D.arrowMap F a ma) := (F.linearization D.C).B.right _

theorem arrowMap_value {a : M} (ma : r a (D.C.carrier)) (v : Vector k (F.basis D.C.objects)) :
    (D.arrowMap F a ma v).1 = D.restrictVector (X:=(F.linearization D.C).fields) a v.1 :=
  ((F.linearization D.C).B.value _ v).symm

theorem arrowMap_generator {a C x : M} (ma : r a (D.C.carrier)) (mC : r C D.C.objects) (mx : r x (F.obj C)) :
    (D.arrowMap F a ma (D.keyVector F mC mx)).1=((F.pointed D.C).elem k (F.act a (h.opair C x))) := by
  let P := F.pointed D.C
  let i : Point (r:=r) P.basis := ⟨h.opair C x,F.mem_basis.2 ⟨C,mC,x,mx,rfl⟩⟩
  have m := ((P.nonzero _).1 i.2).1
  change ((F.linearization D.C).B.op (ContractedMonoidRing.vector k (D.C.monoid) a ma) (basisVector k i)).1=_
  rw [← P.vector_basis k i m]
  exact congrArg Subtype.val ((F.linearization D.C).on_action _ ma _ m)

def projection {U : M} (hu : r U (D.stages)) :=
  D.arrowMap F (D.identityArrow U) ((D.presentation).id_mem U hu)

theorem projection_basis {U C x : M} (hu : r U (D.stages)) (mc : r C D.C.objects) (mx : r x (F.obj C)) :
    D.projection F hu (D.keyVector F mc mx) = if C=D.rep U then D.keyVector F mc mx else 0 := by
  let P := F.pointed D.C
  have act := D.arrowMap_generator F ((D.presentation).id_mem _ hu) mc mx
  change (D.projection F hu (D.keyVector F mc mx)).1=P.elem k (F.act (Basis.ofArrow h (identity h (D.rep U))) (h.opair C x)) at act
  rw [F.act_arrow] at act
  simp only [identity,source_tag,target_tag,arrow_tag] at act
  by_cases e : C=D.rep U
  · subst C
    rw [if_pos rfl]
    rw [if_pos rfl,F.id (D.C.valid _ (D.spec hu).member) mx] at act
    have key := F.mem_basis.2 ⟨_,mc,_,mx,rfl⟩
    exact Subtype.ext (act.trans (if_neg ((P.nonzero _).1 key).2))
  · rw [if_neg e]
    rw [if_neg (Ne.symm e)] at act
    exact Subtype.ext (act.trans (if_pos rfl))

theorem arrowMap_delta {U V x : M} (hu : r U (D.stages)) (hv : r V (D.stages)) (uv : SubsetOf r U V)
    (mx : r x (F.obj (D.rep V))) : D.arrowMap F (D.restrictionArrow U V) ((D.presentation).res_mem U hu V hv uv)
      (D.deltaVector F k hv mx)=D.deltaVector F k hu (D.point_mem F hu hv uv mx) := by
  let P := F.pointed D.C
  have act := D.arrowMap_generator F ((D.presentation).res_mem U hu V hv uv) (D.spec hv).member mx
  have e : F.act (D.restrictionArrow U V) (h.opair (D.rep V) x)=h.opair (D.rep U) (D.point F U V x) := by
    change F.act (Basis.ofArrow h (tag h _ _ _)) _ = _
    simp only [F.act_arrow,target_tag,source_tag,arrow_tag,ite_true,point]
  change (D.arrowMap F (D.restrictionArrow U V) _ (D.deltaVector F k hv mx)).1=P.elem k (F.act (D.restrictionArrow U V) (h.opair (D.rep V) x)) at act
  rw [e] at act
  have key := F.mem_basis.2 ⟨_,(D.spec hu).member,_,D.point_mem F hu hv uv mx,rfl⟩
  exact Subtype.ext (act.trans (if_neg ((P.nonzero _).1 key).2))

def augmentationMap : Map k (F.basis D.C.objects) ((Presheaf.terminal L).basis D.C.objects) :=
  mapOfCode k (map_linear k ((Presheaf.augmentation F).basisMap_function D.C))

theorem augmentationMap_coded : Coded k (D.augmentationMap F) := coded_mapOfCode k _

theorem augmentationMap_basis {C x : M} (mc : r C D.C.objects) (mx : r x (F.obj C)) :
    D.augmentationMap F (D.keyVector F mc mx)=D.keyVector (Presheaf.terminal L) mc (show r h.emptySet ((Presheaf.terminal L).obj C) from h.mem_upair.2 (Or.inl rfl)) := by
  have m := F.mem_basis.2 ⟨_,mc,_,mx,rfl⟩
  apply Subtype.ext
  exact ((Presheaf.augmentation F).map_generator D.C m).trans
    (congrArg (FreeModule.basis k ((Presheaf.terminal L).basis D.C.objects)) ((Presheaf.augmentation F).on_pair ..))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
