import WvpCpc.GBC.KernelCornerEquiv
import WvpCpc.GBC.AffineFiberSections

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "K" => Presheaf.augmentationKernel N I S F
private abbrev L := Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S
variable {E : Fields M} {j q : M}
variable (mE : RightModule h (twoElementAlgebra N I S).fields E)
variable (seq : ExactSequence h ((twoElementAlgebra N I S).fields 0) (Presheaf.augmentationKernel N I S F) E
  (L (I:=I) (S:=S) N gH).fields j q)

def translate (E : Fields M) (j z U y v : M) := h.bin (E 2) (h.value j (h.value (D.fromCoordinates F k z U) v)) y

theorem translate_class (E : Fields M) (j z : M) {U y v : M → M} (cu : h.ClassMap U) (cy : h.ClassMap y) (cv : h.ClassMap v) :
    h.ClassMap (fun p => D.translate F N E j z (U p) (y p) (v p)) :=
  ((h.classMap_const (E 2)).apply h ((h.classMap_const j).apply h ((cu.comp h (D.fromCoordinates_class F k z)).apply h cv))).apply h cy

include sub mE seq in
theorem translate_mem {U y : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (my : r y (D.fiber gH N E q U))
    (v : Vector k (D.reducedBasis F z U)) : r (D.translate F N E j z U y v.1) (D.fiber gH N E q U) := by
  have m := (D.mem_kernelCorner F N).1 (D.encode_mem_corner F N sub gH mz hu v)
  exact D.fiber_translate sub gH N mE seq hu my m.1 m.2

include sub mE seq in
theorem unique_coordinate {U x y : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (mx : r x (D.fiber gH N E q U)) (my : r y (D.fiber gH N E q U)) :
    ∃! v, r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F N E j z U y v := by
  have mK := kernel_module h (twoElementAlgebra_ring N I S) (Presheaf.rightModule N F I S)
    (Presheaf.rightModule N (Presheaf.terminal h) I S) ((Presheaf.augmentation F).moduleMap_linear N sub)
  obtain ⟨d,⟨md,fix,eq⟩,uniq⟩ := D.fiber_difference sub gH N mE seq mK hu mx my
  obtain ⟨inj,onto,_⟩ := D.kernelCoordinates F N sub gH mz hu
  obtain ⟨v,mv,ev⟩ := onto.onto d ((D.mem_kernelCorner F N).2 ⟨md,fix⟩)
  refine ⟨v,⟨mv,eq.trans (congrArg (fun t => h.bin (E 2) (h.value j t) y) ev.symm)⟩,?_⟩
  rintro w ⟨mw,ew⟩
  have ek := (D.mem_kernelCorner F N).1 (h.value_mem inj.func mw)
  exact inj.inj w mw v mv ((uniq _ ⟨ek.1,ek.2,ew⟩).trans ev.symm)

private def coordRel (E : Fields M) (j z : M) := {p | r (h.second p) (coefficients k (D.reducedBasis F z (h.first (h.first p)))) ∧
  h.first (h.second (h.first p))=D.translate F N E j z (h.first (h.first p)) (h.second (h.second (h.first p))) (h.second p)}

private theorem coordRel_class (E : Fields M) (j z : M) : D.coordRel F N E j z ∈ classes := by
  have cu := h.classMap_first.comp h h.classMap_first
  have cy := (h.classMap_first.comp h h.classMap_second).comp h h.classMap_second
  exact h.class_conj (h.classMap_second.membership h ((cu.comp h (D.reducedBasis_class F z)).comp h (carrier_class (TwoElementRing.coefficients N).naturals (TwoElementRing.coefficients N).fields)))
    (((h.classMap_first.comp h h.classMap_second).comp h h.classMap_first).equalizer h (D.translate_class F N E j z cu cy h.classMap_second))

def coordinate (E : Fields M) (j z U x y : M) := (h.choiceMap (D.coordRel_class F N E j z)).choose (h.opair U (h.opair x y))

theorem coordinate_class (E : Fields M) (j z : M) {U x y : M → M} (cu : h.ClassMap U) (cx : h.ClassMap x) (cy : h.ClassMap y) :
    h.ClassMap (fun p => D.coordinate F N E j z (U p) (x p) (y p)) :=
  (cu.pair h (cx.pair h cy)).comp h (h.choiceMap (D.coordRel_class F N E j z)).choose_spec.1

include sub mE seq in
theorem coordinate_spec {U x y : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (mx : r x (D.fiber gH N E q U)) (my : r y (D.fiber gH N E q U)) :
    let v := D.coordinate F N E j z U x y
    r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F N E j z U y v := by
  let t := h.opair U (h.opair x y)
  have rel (v : M) : Rel r (D.coordRel F N E j z) t v ↔ r v (coefficients k (D.reducedBasis F z U)) ∧ x=D.translate F N E j z U y v := by
    simp [h.rel_iff,coordRel,t]
  obtain ⟨v,hv,_⟩ := D.unique_coordinate F N sub gH mE seq mz hu mx my
  exact (rel _).1 ((h.choiceMap (D.coordRel_class F N E j z)).choose_spec.2 t ⟨v,(rel _).2 hv⟩)

include sub mE seq in
theorem coordinate_eq {U x y : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (mx : r x (D.fiber gH N E q U)) (my : r y (D.fiber gH N E q U))
    (v : Vector k (D.reducedBasis F z U)) (eq : x=D.translate F N E j z U y v.1) : D.coordinate F N E j z U x y=v.1 :=
  (D.unique_coordinate F N sub gH mE seq mz hu mx my).unique (D.coordinate_spec F N sub gH mE seq mz hu mx my) ⟨v.2,eq⟩

include sub mE seq in
theorem exists_origins : ∃ y : M → M, h.ClassMap y ∧ ∀ U, r U (smallSubsets h H I) → r (y U) (D.fiber gH N E q U) := by
  let C := {p | r (h.second p) (D.fiber gH N E q (h.first p))}
  have cC : C ∈ classes := h.classMap_second.membership h (h.classMap_first.comp h (D.fibers_class gH N E q))
  obtain ⟨y,cy,pick⟩ := h.choiceMap cC
  have rel (U v : M) : Rel r C U v ↔ r v (D.fiber gH N E q U) := by simp [C,h.rel_iff]
  refine ⟨y,cy,fun U hu => (rel U _).1 (pick U ?_)⟩
  obtain ⟨v,hv⟩ := D.fiber_nonempty sub gH N mE seq hu
  exact ⟨v,(rel U v).2 hv⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
