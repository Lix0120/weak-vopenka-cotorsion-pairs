import WvpCpc.GBC.KernelCornerEquiv
import WvpCpc.GBC.PresheafVanishing
import WvpCpc.GBC.AffineFibers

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

include sub in
theorem coordinate_sections_zero (mz : r z (F.obj H))
    (van : ∀ t, Linear h ((twoElementAlgebra N I S).fields 0) (L (I:=I) (S:=S) N gH).fields K t →
      ∀ x, r x ((L (I:=I) (S:=S) N gH).fields 0) → h.value t x=K 1)
    (f : M) (_hf : IsFunction r J (h.range f) f)
    (mem : ∀ i, r i J → r (h.value f i) (coefficients k (D.reducedBasis F z i)))
    (res : ∀ i, r i J → ∀ j, r j J → SubsetOf r i j → h.value (D.push F k z i j) (h.value f j)=h.value f i) :
    ∀ i, r i J → h.value f i=FreeModule.zero k (D.reducedBasis F z i) := by
  let e (i : M) := h.value (D.fromCoordinates F k z i) (h.value f i)
  have ce : h.ClassMap e := (D.fromCoordinates_class F k z).apply h ((h.classMap_const f).apply h h.classMap_id)
  obtain ⟨_,t,ft,ev,_⟩ := ce.onSet h J
  have mv (i : M) (hi : r i J) : r (e i) (K 0) ∧ restrictVector (I:=I) (S:=S) (X:=K) N (D.identityArrow i) (e i)=e i :=
    (D.mem_kernelCorner F N).1 (D.encode_mem_corner F N sub gH mz hi ⟨_,mem i hi⟩)
  have comp : D.CompatibleModule (X:=K) N t := by
    refine ⟨h.IsFunction_of_values ft (fun i hi => (ev i hi).symm ▸ (mv i hi).1),?_,?_⟩
    · intro i hi
      rw [ev i hi]
      exact (mv i hi).2
    · intro i hi j hj ij
      rw [ev i hi,ev j hj]
      exact (D.restrict_encode_corner F N sub gH mz hi hj ij ⟨_,mem j hj⟩).trans
        (congrArg (h.value (D.fromCoordinates F k z i)) (res i hi j hj ij))
  have mK := kernel_module h (twoElementAlgebra_ring N I S) (Presheaf.rightModule N F I S)
    (Presheaf.rightModule N (Presheaf.terminal h) I S) ((Presheaf.augmentation F).moduleMap_linear N sub)
  obtain ⟨p,⟨lp,onU⟩,_⟩ := D.existsUnique_from_compatible sub gH N mK comp
  intro i hi
  have x : e i=K 1 := (ev i hi).symm.trans ((onU i hi).symm.trans (van p lp _ (D.inclusionDelta_mem sub gH N hi)))
  let v : Vector k (D.reducedBasis F z i) := ⟨_,mem i hi⟩
  have zero : D.encode F k sub gH mz hi v=0 := Subtype.ext x
  exact congrArg Subtype.val ((D.decode_encode F k sub gH mz hi v).symm.trans
    ((congrArg (D.decode F k z i) zero).trans (map_zero _)))

end
end Cotorsion.GBC.BoundedGraph.Charts
