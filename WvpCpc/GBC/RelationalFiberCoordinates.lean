import WvpCpc.GBC.RelationalFibers
import WvpCpc.GBC.RelationalKernelCorner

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

def translate (E : Fields M) (j z U y v : M) := h.bin (E 2) (h.value j (h.value (D.fromCoordinates F k z U) v)) y

theorem translate_class (E : Fields M) (j z : M) {U y v : M → M} (cu : h.ClassMap U) (cy : h.ClassMap y) (cv : h.ClassMap v) :
    h.ClassMap (fun p => D.translate F E j z (U p) (y p) (v p)) :=
  ((h.classMap_const (E 2)).apply h ((h.classMap_const j).apply h ((cu.comp h (D.fromCoordinates_class F k z)).apply h cv))).apply h cy

include mE seq in
theorem translate_mem {U y : M} (mz : r z (F.obj D.H)) (hu : r U J) (my : D.LiftAt E q U y)
    (v : Vector k (D.reducedBasis F z U)) : D.LiftAt E q U (D.translate F E j z U y v.1) := by
  have m := (D.mem_kernelCorner F).1 (D.encode_mem_corner F mz hu v)
  exact D.presentation.liftAt_translate k D.sourceModule D.C.algebra mE seq hu my m.1 m.2

include mE seq in
theorem unique_coordinate {U x y : M} (mz : r z (F.obj D.H)) (hu : r U J) (mx : D.LiftAt E q U x) (my : D.LiftAt E q U y) :
    ∃! v, r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F E j z U y v := by
  have mK := kernel_module h D.C.algebra_ring (F.rightModule D.C)
    ((Presheaf.terminal L).rightModule D.C) ((Presheaf.augmentation F).moduleMap_linear D.C)
  obtain ⟨d,⟨md,fix,eq⟩,uniq⟩ := D.presentation.liftAt_difference k D.sourceModule D.C.algebra mE seq mK hu mx my
  obtain ⟨inj,onto,_⟩ := D.kernelCoordinates F mz hu
  obtain ⟨v,mv,ev⟩ := onto.onto d ((D.mem_kernelCorner F).2 ⟨md,fix⟩)
  refine ⟨v,⟨mv,eq.trans (congrArg (fun t => h.bin (E 2) (h.value j t) y) ev.symm)⟩,?_⟩
  rintro w ⟨mw,ew⟩
  have ek := (D.mem_kernelCorner F).1 (h.value_mem inj.func mw)
  exact inj.inj w mw v mv ((uniq _ ⟨ek.1,ek.2,ew⟩).trans ev.symm)

private def coordRel (E : Fields M) (j z : M) := {p | r (h.second p) (coefficients k (D.reducedBasis F z (h.first (h.first p)))) ∧
  h.first (h.second (h.first p))=D.translate F E j z (h.first (h.first p)) (h.second (h.second (h.first p))) (h.second p)}

private theorem coordRel_class (E : Fields M) (j z : M) : D.coordRel F E j z ∈ classes := by
  have cu := h.classMap_first.comp h h.classMap_first
  have cy := (h.classMap_first.comp h h.classMap_second).comp h h.classMap_second
  exact h.class_conj (h.classMap_second.membership h ((cu.comp h (D.reducedBasis_class F z)).comp h (carrier_class (TwoElementRing.coefficients N).naturals (TwoElementRing.coefficients N).fields)))
    (((h.classMap_first.comp h h.classMap_second).comp h h.classMap_first).equalizer h (D.translate_class F E j z cu cy h.classMap_second))

def coordinate (E : Fields M) (j z U x y : M) := (h.choiceMap (D.coordRel_class F E j z)).choose (h.opair U (h.opair x y))

theorem coordinate_class (E : Fields M) (j z : M) {U x y : M → M} (cu : h.ClassMap U) (cx : h.ClassMap x) (cy : h.ClassMap y) :
    h.ClassMap (fun p => D.coordinate F E j z (U p) (x p) (y p)) :=
  (cu.pair h (cx.pair h cy)).comp h (h.choiceMap (D.coordRel_class F E j z)).choose_spec.1

include mE seq in
theorem coordinate_spec {U x y : M} (mz : r z (F.obj D.H)) (hu : r U J) (mx : D.LiftAt E q U x) (my : D.LiftAt E q U y) :
    let v := D.coordinate F E j z U x y
    r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F E j z U y v := by
  let t := h.opair U (h.opair x y)
  have rel (v : M) : Rel r (D.coordRel F E j z) t v ↔ r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F E j z U y v := by
    simp [h.rel_iff,coordRel,t]
  obtain ⟨v,hv,_⟩ := D.unique_coordinate F mE seq mz hu mx my
  exact (rel _).1 ((h.choiceMap (D.coordRel_class F E j z)).choose_spec.2 t ⟨v,(rel _).2 hv⟩)

include mE seq in
theorem coordinate_eq {U x y : M} (mz : r z (F.obj D.H)) (hu : r U J) (mx : D.LiftAt E q U x) (my : D.LiftAt E q U y)
    (v : Vector k (D.reducedBasis F z U)) (eq : x=D.translate F E j z U y v.1) : D.coordinate F E j z U x y=v.1 :=
  (D.unique_coordinate F mE seq mz hu mx my).unique (D.coordinate_spec F mE seq mz hu mx my) ⟨v.2,eq⟩

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
