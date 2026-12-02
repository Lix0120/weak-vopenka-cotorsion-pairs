import WvpCpc.GBC.RelationalFiberCoordinates
import WvpCpc.GBC.RelationalTranslations

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf) {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "K" => F.augmentationKernel D.C
local notation "J" => D.stages
variable {E : Fields M} {j q : M}
variable (mE : RightModule h D.C.algebra.fields E)
variable (seq : ExactSequence h (D.C.algebra.fields 0) (F.augmentationKernel D.C) E D.sourceModule.fields j q)

theorem restrictVector_class {U V x : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) (cx : h.ClassMap x) :
    h.ClassMap (fun t => D.restrictVector (X:=E) (D.restrictionArrow (U t) (V t)) (x t)) := by
  have arrow := ((cu.comp h D.rep_class).pair h ((cv.comp h D.rep_class).pair h (D.res_class cu cv))).comp h (BoundedGraph.Basis.ofArrow_class h)
  exact ((h.classMap_const (E 3)).apply h (arrow.comp h (ContractedMonoidRing.elem_class k D.C.monoid))).apply h cx

include mE in
theorem restrictVector_comp {U V W x : M} (mu : r U J) (mv : r V J) (mw : r W J) (uv : SubsetOf r U V)
    (vw : SubsetOf r V W) (mx : r x (E 0)) :
    D.restrictVector (X:=E) (D.restrictionArrow U V) (D.restrictVector (X:=E) (D.restrictionArrow V W) x) =
      D.restrictVector (X:=E) (D.restrictionArrow U W) x := by
  let Q := mE.points k D.C.algebra
  exact (Q.mul_act (D.presentation.res_mem _ mv _ mw vw) (D.presentation.res_mem _ mu _ mv uv) mx).symm.trans
    (congrArg (fun a => Q.act a x) (D.restriction_mul mu mv mw uv vw))

variable {o : M → M} (co : h.ClassMap o) (mo : ∀ U, r U D.stages → D.LiftAt E q U (o U))

def fiberShift (E : Fields M) (j z : M) (o : M → M) (U V : M) := D.coordinate F E j z U
  (D.restrictVector (X:=E) (D.restrictionArrow U V) (o V)) (o U)

include mE seq in
theorem fiberShift_values (hm : ∀ U, r U J → D.LiftAt E q U (o U)) (mz : r z (F.obj D.H)) {U V : M} (hu : r U J) (hv : r V J) (uv : SubsetOf r U V) :
    r (D.fiberShift F E j z o U V) (coefficients k (D.reducedBasis F z U)) ∧ D.restrictVector (X:=E) (D.restrictionArrow U V) (o V)=
      D.translate F E j z U (o U) (D.fiberShift F E j z o U V) := by
  exact D.coordinate_spec F mE seq mz hu (D.restrict_lift mE seq hu hv uv (hm _ hv)) (hm _ hu)


include mE seq in
theorem translate_zero {U y : M} (mz : r z (F.obj D.H)) (hu : r U J) (my : r y (E 0)) :
    D.translate F E j z U y (FreeModule.zero k (D.reducedBasis F z U))=y := by
  have mK := kernel_module h D.C.algebra_ring (F.rightModule D.C)
    ((Presheaf.terminal L).rightModule D.C) ((Presheaf.augmentation F).moduleMap_linear D.C)
  have zero : h.value (D.fromCoordinates F k z U) (FreeModule.zero k (D.reducedBasis F z U))=K 1 :=
    congrArg Subtype.val (map_zero (D.encode F k mz hu))
  rw [translate,zero,seq.left.map_zero h mK mE,mE.zero_add _ my]

include mE seq in
theorem translate_add {U y : M} (mz : r z (F.obj D.H)) (hu : r U J) (my : r y (E 0))
    (v w : Vector k (D.reducedBasis F z U)) :
    D.translate F E j z U y (v+w).1 = D.translate F E j z U (D.translate F E j z U y w.1) v.1 := by
  let e := D.encode F k mz hu
  have mk (t : Vector k (D.reducedBasis F z U)) : r (e t).1 (K 0) := ((D.mem_kernelCorner F).1 (D.encode_mem_corner F mz hu t)).1
  have add : (e (v+w)).1=h.bin (K 2) (e v).1 (e w).1 :=
    (congrArg Subtype.val (map_add e v w)).trans (h.restrictBin_value _ (mk v) (mk w)).symm
  change h.bin (E 2) (h.value j (e (v+w)).1) y=h.bin (E 2) (h.value j (e v).1) (h.bin (E 2) (h.value j (e w).1) y)
  rw [add,seq.left.map_add _ (mk v) _ (mk w),mE.assoc _ (h.value_mem seq.left.func (mk v)) _ (h.value_mem seq.left.func (mk w)) _ my]

include mE seq in
theorem restrict_translate {U V y : M} (mz : r z (F.obj D.H)) (hu : r U J) (hv : r V J) (uv : SubsetOf r U V)
    (my : r y (E 0)) (v : Vector k (D.reducedBasis F z V)) :
    D.restrictVector (X:=E) (D.restrictionArrow U V) (D.translate F E j z V y v.1) =
      D.translate F E j z U (D.restrictVector (X:=E) (D.restrictionArrow U V) y) (h.value (D.push F k z U V) v.1) := by
  let e := D.encode F k mz hv v
  have mk : r e.1 (K 0) := ((D.mem_kernelCorner F).1 (D.encode_mem_corner F mz hv v)).1
  have ma := ContractedMonoidRing.elem_mem k D.C.monoid (D.presentation.res_mem _ hu _ hv uv)
  apply (mE.smul_add _ ma _ (h.value_mem seq.left.func mk) _ my).trans
  apply congrArg (fun d => h.bin (E 2) d _)
  exact (seq.left.map_smul _ ma _ mk).symm.trans (congrArg (h.value j) (D.restrict_encode_corner F mz hu hv uv v))

include mE seq mo in
theorem restrict_translate_origin (mz : r z (F.obj D.H)) {U V : M} (hu : r U J) (hv : r V J) (uv : SubsetOf r U V)
    (v : Vector k (D.reducedBasis F z V)) :
    D.restrictVector (X:=E) (D.restrictionArrow U V) (D.translate F E j z V (o V) v.1) =
      D.translate F E j z U (o U) (h.bin (FreeModule.add k (D.reducedBasis F z U)) (h.value (D.push F k z U V) v.1) (D.fiberShift F E j z o U V)) := by
  obtain ⟨mt,rt⟩ := D.fiberShift_values F mE seq (o:=o) mo mz hu hv uv
  rw [D.restrict_translate F mE seq mz hu hv uv (mo _ hv).1 v,rt]
  exact (D.translate_add F mE seq mz hu (mo _ hu).1
    (D.pushMap F k z hu hv uv v) ⟨_,mt⟩).symm

include mE seq co mo in
def fiberTranslations (mz : r z (F.obj D.H)) : D.Translations F k z where
  shift := D.fiberShift F E j z o
  shift_class cu cv := D.coordinate_class F E j z cu (D.restrictVector_class cu cv (cv.comp h co)) (cu.comp h co)
  mem hu hv uv := (D.fiberShift_values F mE seq (o:=o) mo mz hu hv uv).1
  self {U} hu := by
    let t := D.restrictVector (X:=E) (D.restrictionArrow U U) (o U)
    have self : t=o U := (congrArg (fun a => D.restrictVector (X:=E) a (o U)) (D.restriction_self hu)).trans (mo _ hu).2.1
    apply D.coordinate_eq F mE seq mz hu (show D.LiftAt E q U t from self.symm ▸ mo _ hu) (mo _ hu) 0
    exact self.trans (D.translate_zero F mE seq mz hu (mo _ hu).1).symm
  comp {U V W} hu hv hw uv vw := by
    obtain ⟨mt,rt⟩ := D.fiberShift_values F mE seq (o:=o) mo mz hv hw vw
    have mt' := (D.fiberShift_values F mE seq (o:=o) mo mz hu hv uv).1
    let v : Vector k (D.reducedBasis F z V) := ⟨_,mt⟩
    let u : Vector k (D.reducedBasis F z U) := ⟨_,mt'⟩
    have uw : SubsetOf r U W := fun x hx => vw x (uv x hx)
    apply D.coordinate_eq F mE seq mz hu (D.restrict_lift mE seq hu hw uw (mo _ hw)) (mo _ hu)
      (D.pushMap F k z hu hv uv v + u)
    rw [← D.restrictVector_comp mE hu hv hw uv vw (mo _ hw).1,rt]
    exact D.restrict_translate_origin F mE seq mo mz hu hv uv v

include mE seq co mo in
theorem section_of_coordinates (mz : r z (F.obj D.H)) {f : M}
    (mem : ∀ U, r U J → r (h.value f U) (coefficients k (D.reducedBasis F z U)))
    (comp : ∀ U, r U J → ∀ V, r V J → SubsetOf r U V →
      h.bin (FreeModule.add k (D.reducedBasis F z U)) (h.value (D.push F k z U V) (h.value f V)) (D.fiberShift F E j z o U V)=h.value f U) :
    ∃ t, Linear h (D.C.algebra.fields 0) D.sourceModule.fields E t ∧
      ∀ x, r x (D.sourceModule.fields 0) → h.value q (h.value t x)=x := by
  have c := D.translate_class F E j z h.classMap_id co ((h.classMap_const f).apply h h.classMap_id)
  obtain ⟨_,w,fw,ev,_⟩ := c.onSet h J
  have m (U : M) (mu : r U J) : D.LiftAt E q U (h.value w U) :=
    (ev U mu).symm ▸ D.translate_mem F mE seq mz mu (mo _ mu) ⟨_,mem U mu⟩
  apply D.section_of_lifts mE seq (h.IsFunction_of_values fw (fun U mu => (m U mu).1)) m
  intro U mu V mv uv
  rw [ev U mu,ev V mv]
  exact (D.restrict_translate_origin F mE seq mo mz mu mv uv ⟨_,mem V mv⟩).trans
    (congrArg (D.translate F E j z U (o U)) (comp U mu V mv uv))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
