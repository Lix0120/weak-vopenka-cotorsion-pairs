import WvpCpc.GBC.FiberCoordinates
import WvpCpc.GBC.FiniteAffineSections
import WvpCpc.GBC.ProjectedFibers

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "K" => Presheaf.augmentationKernel N I S F
local notation "J" => smallSubsets h H I
private abbrev L := Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S
variable {E : Fields M} {j q : M}
variable (mE : RightModule h (twoElementAlgebra N I S).fields E)
variable (seq : ExactSequence h ((twoElementAlgebra N I S).fields 0) (Presheaf.augmentationKernel N I S F) E
  (L (I:=I) (S:=S) N gH).fields j q)
variable {o : M → M} (co : h.ClassMap o) (mo : ∀ U, r U (smallSubsets h H I) → r (o U) (D.fiber gH N E q U))

def fiberShift (E : Fields M) (j z : M) (o : M → M) (U V : M) := D.coordinate F N E j z U
  (restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) (o V)) (o U)

include sub mE seq in
theorem fiberShift_values (hm : ∀ U, r U J → r (o U) (D.fiber gH N E q U)) (mz : r z (F.obj H)) {U V : M} (hu : r U J) (hv : r V J) (uv : SubsetOf r U V) :
    r (D.fiberShift F N E j z o U V) (coefficients k (D.reducedBasis F z U)) ∧ restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) (o V)=
      D.translate F N E j z U (o U) (D.fiberShift F N E j z o U V) := by
  exact D.coordinate_spec F N sub gH mE seq mz hu (D.fiber_restrict sub gH N mE seq hu hv uv (hm _ hv)) (hm _ hu)


include sub mE seq in
theorem translate_zero {U y : M} (mz : r z (F.obj H)) (hu : r U J) (my : r y (E 0)) :
    D.translate F N E j z U y (FreeModule.zero k (D.reducedBasis F z U))=y := by
  have mK := kernel_module h (twoElementAlgebra_ring N I S) (Presheaf.rightModule N F I S)
    (Presheaf.rightModule N (Presheaf.terminal h) I S) ((Presheaf.augmentation F).moduleMap_linear N sub)
  have zero : h.value (D.fromCoordinates F k z U) (FreeModule.zero k (D.reducedBasis F z U))=K 1 :=
    congrArg Subtype.val (map_zero (D.encode F k sub gH mz hu))
  rw [translate,zero,seq.left.map_zero h mK mE,mE.zero_add _ my]

include sub mE seq in
theorem translate_add {U y : M} (mz : r z (F.obj H)) (hu : r U J) (my : r y (E 0))
    (v w : Vector k (D.reducedBasis F z U)) :
    D.translate F N E j z U y (v+w).1 = D.translate F N E j z U (D.translate F N E j z U y w.1) v.1 := by
  let e := D.encode F k sub gH mz hu
  have mk (t : Vector k (D.reducedBasis F z U)) : r (e t).1 (K 0) := ((D.mem_kernelCorner F N).1 (D.encode_mem_corner F N sub gH mz hu t)).1
  have add : (e (v+w)).1=h.bin (K 2) (e v).1 (e w).1 :=
    (congrArg Subtype.val (map_add e v w)).trans (h.restrictBin_value _ (mk v) (mk w)).symm
  change h.bin (E 2) (h.value j (e (v+w)).1) y=h.bin (E 2) (h.value j (e v).1) (h.bin (E 2) (h.value j (e w).1) y)
  rw [add,seq.left.map_add _ (mk v) _ (mk w),mE.assoc _ (h.value_mem seq.left.func (mk v)) _ (h.value_mem seq.left.func (mk w)) _ my]

include sub mE seq in
theorem restrict_translate {U V y : M} (mz : r z (F.obj H)) (hu : r U J) (hv : r V J) (uv : SubsetOf r U V)
    (my : r y (E 0)) (v : Vector k (D.reducedBasis F z V)) :
    restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) (D.translate F N E j z V y v.1) =
      D.translate F N E j z U (restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) y) (h.value (D.push F k z U V) v.1) := by
  let e := D.encode F k sub gH mz hv v
  have mk : r e.1 (K 0) := ((D.mem_kernelCorner F N).1 (D.encode_mem_corner F N sub gH mz hv v)).1
  have ma := ContractedMonoidRing.elem_mem k (injectiveMonoid h I S) ((D.stage_presentation sub gH).res_mem _ hu _ hv uv)
  apply (mE.smul_add _ ma _ (h.value_mem seq.left.func mk) _ my).trans
  apply congrArg (fun d => h.bin (E 2) d _)
  exact (seq.left.map_smul _ ma _ mk).symm.trans (congrArg (h.value j) (D.restrict_encode_corner F N sub gH mz hu hv uv v))

include sub mE seq mo in
theorem restrict_translate_origin (mz : r z (F.obj H)) {U V : M} (hu : r U J) (hv : r V J) (uv : SubsetOf r U V)
    (v : Vector k (D.reducedBasis F z V)) :
    restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) (D.translate F N E j z V (o V) v.1) =
      D.translate F N E j z U (o U) (h.bin (FreeModule.add k (D.reducedBasis F z U)) (h.value (D.push F k z U V) v.1) (D.fiberShift F N E j z o U V)) := by
  obtain ⟨mt,rt⟩ := D.fiberShift_values F N sub gH mE seq mo mz hu hv uv
  rw [D.restrict_translate F N sub gH mE seq mz hu hv uv ((D.mem_fiber gH N).1 (mo _ hv)).1 v,rt]
  exact (D.translate_add F N sub gH mE seq mz hu ((D.mem_fiber gH N).1 (mo _ hu)).1
    (D.pushMap F k z sub gH hu hv uv v) ⟨_,mt⟩).symm

include sub mE seq co mo in
def fiberTranslations (mz : r z (F.obj H)) : D.Translations F k z where
  shift := D.fiberShift F N E j z o
  shift_class cu cv := D.coordinate_class F N E j z cu (D.restrictVector_class N cu cv (cv.comp h co)) (cu.comp h co)
  mem hu hv uv := (D.fiberShift_values F N sub gH mE seq mo mz hu hv uv).1
  self {U} hu := by
    let t := restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U U) (o U)
    have self : t=o U := (congrArg (fun a => restrictVector (I:=I) (S:=S) (X:=E) N a (o U)) (D.restriction_self hu)).trans ((D.mem_fiber gH N).1 (mo _ hu)).2.1
    apply D.coordinate_eq F N sub gH mE seq mz hu (show r t _ from self.symm ▸ mo _ hu) (mo _ hu) 0
    exact self.trans (D.translate_zero F N sub gH mE seq mz hu ((D.mem_fiber gH N).1 (mo _ hu)).1).symm
  comp {U V W} hu hv hw uv vw := by
    obtain ⟨mt,rt⟩ := D.fiberShift_values F N sub gH mE seq mo mz hv hw vw
    have mt' := (D.fiberShift_values F N sub gH mE seq mo mz hu hv uv).1
    let v : Vector k (D.reducedBasis F z V) := ⟨_,mt⟩
    let u : Vector k (D.reducedBasis F z U) := ⟨_,mt'⟩
    have uw : SubsetOf r U W := fun x hx => vw x (uv x hx)
    apply D.coordinate_eq F N sub gH mE seq mz hu (D.fiber_restrict sub gH N mE seq hu hw uw (mo _ hw)) (mo _ hu)
      (D.pushMap F k z sub gH hu hv uv v + u)
    rw [← D.restrictVector_comp sub gH N mE hu hv hw uv vw ((D.mem_fiber gH N).1 (mo _ hw)).1,rt]
    exact D.restrict_translate_origin F N sub gH mE seq mo mz hu hv uv v

end
end Cotorsion.GBC.BoundedGraph.Charts
