import WvpCpc.GBC.RelationalCoordinateMaps
import WvpCpc.GBC.RelationalAssemblingMaps

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf)
variable {z : M}
noncomputable section
open scoped Classical
local notation "k" => TwoElementRing.coefficients N

private theorem constant_on_basis {J : M} (A : M) (v : Vector k J) :
    ∃ f : Map k A J, Coded k f ∧ ∀ i : Point (r:=r) A, f (basisVector k i)=v := by
  obtain ⟨_,t,ft,ev,_⟩ := (h.classMap_const v.1).onSet h A
  have t' := h.IsFunction_of_values ft (fun x hx => (ev x hx).symm ▸ v.2)
  have ext := lift_spec k (FreeModule.module k J) t'
  exact ⟨_,coded_mapOfCode k ext.1,fun i => Subtype.ext ((ext.2 _ i.2).trans (ev _ i.2))⟩

theorem encode_fixed {U : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (v : Vector k (D.reducedBasis F z U)) :
    D.projection F hu (D.encode F k mz hu v)=D.encode F k mz hu v := by
  let e := D.encode F k mz hu
  let p := D.projection F hu
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z mz hu).1
  have cp := D.arrowMap_coded F ((D.presentation).id_mem _ hu)
  apply LinearMap.congr_fun ((cp.comp k ce).ext k ce ?_) v
  intro i
  change p (e (basisVector k i))=e (basisVector k i)
  rw [show e (basisVector k i)=_ from D.encode_basis F k mz hu i,map_sub]
  have fix {x : M} (mx : r x (F.obj (D.rep U))) : p (D.deltaVector F k hu mx)=D.deltaVector F k hu mx :=
    (D.projection_basis F hu (D.spec hu).member mx).trans (if_pos rfl)
  rw [fix,fix]

theorem augmentation_encode {U : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (v : Vector k (D.reducedBasis F z U)) :
    D.augmentationMap F (D.encode F k mz hu v)=0 := by
  let e := D.encode F k mz hu
  let a := D.augmentationMap F
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z mz hu).1
  have ca := D.augmentationMap_coded F
  have cz : Coded k (0 : Map k (D.reducedBasis F z U) ((Presheaf.terminal L).basis D.C.objects)) := Coded.of_class k _ (h.classMap_const _) (fun _ => rfl)
  apply LinearMap.congr_fun ((ca.comp k ce).ext k cz ?_) v
  intro i
  change a (e (basisVector k i))=0
  rw [show e (basisVector k i)=_ from D.encode_basis F k mz hu i,map_sub]
  have aug {x : M} (mx : r x (F.obj (D.rep U))) : a (D.deltaVector F k hu mx)=
      D.keyVector (Presheaf.terminal L) (D.spec hu).member (show r h.emptySet ((Presheaf.terminal L).obj (D.rep U)) from h.mem_upair.2 (Or.inl rfl)) :=
    D.augmentationMap_basis F _ mx
  rw [aug,aug,sub_self]

theorem encode_decode {U : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (v : Vector k (F.basis D.C.objects))
    (fixed : D.projection F hu v=v) (aug : D.augmentationMap F v=0) :
    D.encode F k mz hu (D.decode F k z U v)=v := by
  let e := D.encode F k mz hu
  let d := D.decode F k z U
  let p := D.projection F hu
  let a := D.augmentationMap F
  let base := D.deltaVector F k hu (D.baseValue_mem F mz hu)
  obtain ⟨b,cb,eb⟩ := constant_on_basis (N:=N) ((Presheaf.terminal L).basis D.C.objects) base
  have ce := coded_mapOfCode k (D.fromCoordinates_spec F k z mz hu).1
  have cd := coded_mapOfCode k (D.toCoordinates_spec F k z U).1
  have cp := D.arrowMap_coded F ((D.presentation).id_mem _ hu)
  have ca := D.augmentationMap_coded F
  have all : e.comp d = p - (b.comp a).comp p := by
    apply (ce.comp k cd).ext k (cp.sub k ((cb.comp k ca).comp k cp))
    rintro ⟨i,mi⟩
    obtain ⟨C,mc,x,mx,rfl⟩ := F.mem_basis.1 mi
    change e (d (D.keyVector F mc mx)) = p (D.keyVector F mc mx) - b (a (p (D.keyVector F mc mx)))
    rw [show p (D.keyVector F mc mx)=_ from D.projection_basis F hu mc mx]
    by_cases same : C=D.rep U
    · subst C
      rw [if_pos rfl,show a (D.keyVector F mc mx)=_ from D.augmentationMap_basis F mc mx]
      change e (D.decode F k z U (D.deltaVector F k hu mx)) = D.deltaVector F k hu mx-b (basisVector k _)
      rw [D.decode_delta F k hu mx,eb]
      exact D.encode_reduced F k mz hu mx
    · have drop : d (D.keyVector F mc mx)=0 := Subtype.ext (((D.toCoordinates_spec F k z U).2 _ mc _ mx).trans (if_neg same))
      rw [if_neg same,drop,map_zero,map_zero,map_zero,sub_zero]
  have pv : p v=v := fixed
  have av : a v=0 := aug
  have eq := LinearMap.congr_fun all v
  change e (d v)=p v-b (a (p v)) at eq
  simpa only [pv,av,map_zero,sub_zero] using eq

theorem restrict_encode {U V : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (hv : r V (D.stages)) (uv : SubsetOf r U V)
    (v : Vector k (D.reducedBasis F z V)) :
    D.arrowMap F (D.restrictionArrow U V) ((D.presentation).res_mem U hu V hv uv) (D.encode F k mz hv v) =
      D.encode F k mz hu (mapOfCode k (D.push_spec F k z hu hv uv).1 v) := by
  let T := D.arrowMap F (D.restrictionArrow U V) ((D.presentation).res_mem U hu V hv uv)
  let P := mapOfCode k (D.push_spec F k z hu hv uv).1
  have cT := D.arrowMap_coded F ((D.presentation).res_mem U hu V hv uv)
  have cV := coded_mapOfCode k (D.fromCoordinates_spec F k z mz hv).1
  have cU := coded_mapOfCode k (D.fromCoordinates_spec F k z mz hu).1
  apply LinearMap.congr_fun ((cT.comp k cV).ext k (cU.comp k (coded_mapOfCode k (D.push_spec F k z hu hv uv).1)) ?_) v
  intro i
  have mx := ((D.mem_reducedBasis F).1 i.2).1
  have res := D.point_mem F hu hv uv mx
  have op : P (basisVector k i)=D.reducedVector F k res z := Subtype.ext ((D.push_spec F k z hu hv uv).2 _ i.2)
  change T (D.encode F k mz hv (basisVector k i))=D.encode F k mz hu (P (basisVector k i))
  rw [op,D.encode_basis F k mz hv i,map_sub,D.encode_reduced F k mz hu res]
  have tr {x : M} (mem : r x (F.obj (D.rep V))) : T (D.deltaVector F k hv mem)=D.deltaVector F k hu (D.point_mem F hu hv uv mem) :=
    D.arrowMap_delta F hu hv uv mem
  rw [tr,tr]
  apply congrArg (D.deltaVector F k hu res - ·)
  exact Subtype.ext (congrArg (D.deltaAt F k U) (D.point_base F mz hu hv uv))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
