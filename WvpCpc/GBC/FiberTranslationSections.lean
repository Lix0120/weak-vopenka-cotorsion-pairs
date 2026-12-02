import WvpCpc.GBC.FiberTranslations
import WvpCpc.GBC.ChartSectionZero

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "J" => smallSubsets h H I
private abbrev L := Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S
variable {E : Fields M} {j q : M}
variable (mE : RightModule h (twoElementAlgebra N I S).fields E)
variable (seq : ExactSequence h ((twoElementAlgebra N I S).fields 0) (Presheaf.augmentationKernel N I S F) E
  (L (I:=I) (S:=S) N gH).fields j q)
variable {o : M → M} (co : h.ClassMap o) (mo : ∀ U, r U (smallSubsets h H I) → r (o U) (D.fiber gH N E q U))

include sub mE seq co mo in
theorem fiberFamily_of_coordinates (mz : r z (F.obj H)) {f : M}
    (mem : ∀ i, r i J → r (h.value f i) (coefficients k (D.reducedBasis F z i)))
    (comp : ∀ i, r i J → ∀ j', r j' J → SubsetOf r i j' →
      h.bin (FreeModule.add k (D.reducedBasis F z i)) (h.value (D.push F k z i j') (h.value f j')) (D.fiberShift F N E j z o i j')=h.value f i) :
    ∃ w, D.FiberFamily gH N E q w ∧ ∀ i, r i J → h.value w i=D.translate F N E j z i (o i) (h.value f i) := by
  have c := D.translate_class F N E j z h.classMap_id co ((h.classMap_const f).apply h h.classMap_id)
  obtain ⟨_,w,fw,ev,_⟩ := c.onSet h J
  have m (i : M) (hi : r i J) : r (h.value w i) (D.fiber gH N E q i) :=
    (ev i hi).symm ▸ D.translate_mem F N sub gH mE seq mz hi (mo _ hi) ⟨_,mem i hi⟩
  refine ⟨w,⟨h.IsFunction_of_values fw (fun i hi => ((D.mem_fiber gH N).1 (m i hi)).1),m,?_⟩,ev⟩
  intro i hi v hv iv
  rw [ev i hi,ev v hv]
  exact (D.restrict_translate_origin F N sub gH mE seq mo mz hi hv iv ⟨_,mem v hv⟩).trans
    (congrArg (D.translate F N E j z i (o i)) (comp i hi v hv iv))

end
end Cotorsion.GBC.BoundedGraph.Charts
