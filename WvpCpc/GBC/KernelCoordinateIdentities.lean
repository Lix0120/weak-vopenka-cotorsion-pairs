import WvpCpc.GBC.CornerCoordinateMaps

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) {z : M}
noncomputable section
open scoped Classical
local notation "k" => TwoElementRing.coefficients N

private theorem constant_on_basis {J : M} (A : M) (v : Vector k J) :
    ∃ f : Map k A J, Coded k f ∧ ∀ i : Point (r:=r) A, f (basisVector k i)=v := by
  obtain ⟨_,t,ft,ev,_⟩ := (h.classMap_const v.1).onSet h A
  have t' := h.IsFunction_of_values ft (fun x hx => (ev x hx).symm ▸ v.2)
  have ext := lift_spec k (FreeModule.module k J) t'
  exact ⟨_,coded_mapOfCode k ext.1,fun i => Subtype.ext ((ext.2 _ i.2).trans (ev _ i.2))⟩

theorem encode_fixed {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (v : Vector k (D.reducedBasis F z U)) :
    D.projection F N sub gH hu (D.encode F k sub gH mz hu v)=D.encode F k sub gH mz hu v := by
  let e := D.encode F k sub gH mz hu
  let p := D.projection F N sub gH hu
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1
  have cp := arrowMap_coded F N ((D.stage_presentation sub gH).id_mem _ hu)
  apply LinearMap.congr_fun ((cp.comp k ce).ext k ce ?_) v
  intro i
  change p (e (basisVector k i))=e (basisVector k i)
  rw [show e (basisVector k i)=_ from D.encode_basis F k sub gH mz hu i,map_sub]
  have fix {x : M} (mx : r x (F.obj (D.rep U))) : p (D.deltaVector F k hu mx)=D.deltaVector F k hu mx :=
    (D.projection_basis F N sub gH hu (D.chart _ hu).member mx).trans (if_pos rfl)
  rw [fix,fix]

theorem augmentation_encode {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (v : Vector k (D.reducedBasis F z U)) :
    augmentationMap F N sub (D.encode F k sub gH mz hu v)=0 := by
  let e := D.encode F k sub gH mz hu
  let a := augmentationMap F N sub
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1
  have ca := augmentationMap_coded F N sub
  have cz : Coded k (0 : Map k (D.reducedBasis F z U) ((Presheaf.terminal h).basis S)) := Coded.of_class k _ (h.classMap_const _) (fun _ => rfl)
  apply LinearMap.congr_fun ((ca.comp k ce).ext k cz ?_) v
  intro i
  change a (e (basisVector k i))=0
  rw [show e (basisVector k i)=_ from D.encode_basis F k sub gH mz hu i,map_sub]
  have aug {x : M} (mx : r x (F.obj (D.rep U))) : a (D.deltaVector F k hu mx)=
      keyVector (Presheaf.terminal h) N (D.chart _ hu).member (show r h.emptySet ((Presheaf.terminal h).obj (D.rep U)) from h.mem_upair.2 (Or.inl rfl)) :=
    augmentationMap_basis F N sub _ mx
  rw [aug,aug,sub_self]

theorem encode_decode {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (v : Vector k (F.basis S))
    (fixed : D.projection F N sub gH hu v=v) (aug : augmentationMap F N sub v=0) :
    D.encode F k sub gH mz hu (D.decode F k z U v)=v := by
  let e := D.encode F k sub gH mz hu
  let d := D.decode F k z U
  let p := D.projection F N sub gH hu
  let a := augmentationMap F N sub
  let base := D.deltaVector F k hu (D.baseValue_mem F sub gH mz hu)
  obtain ⟨b,cb,eb⟩ := constant_on_basis N ((Presheaf.terminal h).basis S) base
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1
  have cd := coded_mapOfCode k (D.toCoordinates_spec F k z U).1
  have cp := arrowMap_coded F N ((D.stage_presentation sub gH).id_mem _ hu)
  have ca := augmentationMap_coded F N sub
  have all : e.comp d = p - (b.comp a).comp p := by
    apply (ce.comp k cd).ext k (cp.sub k ((cb.comp k ca).comp k cp))
    rintro ⟨i,mi⟩
    obtain ⟨C,mc,x,mx,rfl⟩ := F.mem_basis.1 mi
    change e (d (keyVector F N mc mx)) = p (keyVector F N mc mx) - b (a (p (keyVector F N mc mx)))
    rw [show p (keyVector F N mc mx)=_ from D.projection_basis F N sub gH hu mc mx]
    by_cases same : C=D.rep U
    · subst C
      rw [if_pos rfl,show a (keyVector F N mc mx)=_ from augmentationMap_basis F N sub mc mx]
      change e (D.decode F k z U (D.deltaVector F k hu mx)) = D.deltaVector F k hu mx-b (basisVector k _)
      rw [D.decode_delta F k hu mx,eb]
      exact D.encode_reduced F k sub gH mz hu mx
    · have drop : d (keyVector F N mc mx)=0 := Subtype.ext (((D.toCoordinates_spec F k z U).2 _ mc _ mx).trans (if_neg same))
      rw [if_neg same,drop,map_zero,map_zero,map_zero,sub_zero]
  have pv : p v=v := fixed
  have av : a v=0 := aug
  have eq := LinearMap.congr_fun all v
  change e (d v)=p v-b (a (p v)) at eq
  simpa only [pv,av,map_zero,sub_zero] using eq

theorem restrict_encode {U V : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V)
    (v : Vector k (D.reducedBasis F z V)) :
    arrowMap F N (D.restrictionArrow U V) ((D.stage_presentation sub gH).res_mem U hu V hv uv) (D.encode F k sub gH mz hv v) =
      D.encode F k sub gH mz hu (mapOfCode k (D.push_spec F k z sub gH hu hv uv).1 v) := by
  let T := arrowMap F N (D.restrictionArrow U V) ((D.stage_presentation sub gH).res_mem U hu V hv uv)
  let P := mapOfCode k (D.push_spec F k z sub gH hu hv uv).1
  have cT := arrowMap_coded F N ((D.stage_presentation sub gH).res_mem U hu V hv uv)
  have cV := coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hv).1
  have cU := coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1
  apply LinearMap.congr_fun ((cT.comp k cV).ext k (cU.comp k (coded_mapOfCode k (D.push_spec F k z sub gH hu hv uv).1)) ?_) v
  intro i
  have mx := ((D.mem_reducedBasis F).1 i.2).1
  have res := D.point_mem F sub gH hu hv uv mx
  have op : P (basisVector k i)=D.reducedVector F k res z := Subtype.ext ((D.push_spec F k z sub gH hu hv uv).2 _ i.2)
  change T (D.encode F k sub gH mz hv (basisVector k i))=D.encode F k sub gH mz hu (P (basisVector k i))
  rw [op,D.encode_basis F k sub gH mz hv i,map_sub,D.encode_reduced F k sub gH mz hu res]
  have tr {x : M} (mem : r x (F.obj (D.rep V))) : T (D.deltaVector F k hv mem)=D.deltaVector F k hu (D.point_mem F sub gH hu hv uv mem) :=
    D.arrowMap_delta F N sub gH hu hv uv mem
  rw [tr,tr]
  apply congrArg (D.deltaVector F k hu res - ·)
  exact Subtype.ext (congrArg (D.deltaAt F k U) (D.point_base F sub gH mz hu hv uv))

end
end Cotorsion.GBC.BoundedGraph.Charts
