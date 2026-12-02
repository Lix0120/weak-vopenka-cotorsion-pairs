import WvpCpc.GBC.CornerCoordinates

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (k : Coefficients h) (z : M)
noncomputable section

private def restrictBasisValue (t : M) := D.reducedDelta F k z (h.first (h.first t))
  (D.point F (h.first (h.first t)) (h.second (h.first t)) (h.second t))

private theorem restrictBasis_class : h.ClassMap (D.restrictBasisValue F k z) :=
  D.reducedDelta_class F k z (h.classMap_first.comp h h.classMap_first)
    (D.point_class F (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second)

def push (U V : M) := liftFamily k (D.reducedBasis F z ∘ h.second) (D.reducedBasis F z ∘ h.first)
  (D.restrictBasis_class F k z) (h.opair U V)

theorem push_class {U V : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) : h.ClassMap (fun p => D.push F k z (U p) (V p)) :=
  (cu.pair h cv).comp h (liftFamily_class k (h.classMap_second.comp h (D.reducedBasis_class F z))
    (h.classMap_first.comp h (D.reducedBasis_class F z)) (D.restrictBasis_class F k z))

variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
include sub gH in
theorem push_spec {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    Linear h k.carrier (fields k (D.reducedBasis F z V)) (fields k (D.reducedBasis F z U)) (D.push F k z U V) ∧
    ∀ x, r x (D.reducedBasis F z V) → h.value (D.push F k z U V) (FreeModule.basis k (D.reducedBasis F z V) x)=
      D.reducedDelta F k z U (D.point F U V x) := by
  let B := D.reducedBasis F z
  let t := h.opair U V
  have valid (x : M) (mx : r x ((B ∘ h.second) t)) : r (D.restrictBasisValue F k z (h.opair t x)) (coefficients k ((B ∘ h.first) t)) := by
    have m : r x (D.reducedBasis F z V) := by simpa [B,t] using mx
    simpa only [B,t,Function.comp_apply,h.first_pair,h.second_pair,restrictBasisValue] using
      D.reducedDelta_mem F k z (D.point_mem F sub gH hu hv uv ((D.mem_reducedBasis F).1 m).1)
  have L := liftFamily_spec k (I:=B ∘ h.second) (J:=B ∘ h.first) (D.restrictBasis_class F k z) valid
  simpa only [B,t,push,restrictBasisValue,Function.comp_apply,h.first_pair,h.second_pair] using L

include sub gH in
theorem push_reducedDelta {U V x : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V)
    (mx : r x (F.obj (D.rep V))) : h.value (D.push F k z U V) (D.reducedDelta F k z V x)=D.reducedDelta F k z U (D.point F U V x) := by
  have L := D.push_spec F k z sub gH hu hv uv
  by_cases eq : x=D.baseValue F z V
  · subst x
    rw [D.point_base F sub gH mz hu hv uv,reducedDelta,if_pos rfl,reducedDelta,if_pos rfl]
    exact L.1.map_zero h (FreeModule.module k _) (FreeModule.module k _)
  · rw [reducedDelta,if_neg eq]
    exact L.2 _ ((D.mem_reducedBasis F).2 ⟨mx,eq⟩)

include sub gH in
theorem push_comp {U V W : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (hw : r W (smallSubsets h H I))
    (uv : SubsetOf r U V) (vw : SubsetOf r V W) : h.compose (D.push F k z V W) (D.push F k z U V)=D.push F k z U W := by
  have uw : SubsetOf r U W := fun x m => vw x (uv x m)
  have L := D.push_spec F k z sub gH hu hv uv
  have J := D.push_spec F k z sub gH hv hw vw
  have B := D.push_spec F k z sub gH hu hw uw
  have C := Linear.compose h (FreeModule.module k _) J.1 L.1
  apply h.function_ext C.func B.1.func
  intro v mv
  apply linear_eq_of_support k (FreeModule.module k _) C B.1 ⟨v,mv⟩
  intro i _
  rw [h.compose_value J.1.func (basisVector k i).2]
  change h.value _ (h.value _ (FreeModule.basis k (D.reducedBasis F z W) i.1))=h.value _ (FreeModule.basis k (D.reducedBasis F z W) i.1)
  rw [J.2 _ i.2,B.2 _ i.2]
  have m := ((D.mem_reducedBasis F).1 i.2).1
  exact (D.push_reducedDelta F k z sub gH mz hu hv uv (D.point_mem F sub gH hv hw vw m)).trans
    (congrArg (D.reducedDelta F k z U) (D.point_comp F sub gH hu hv hw uv vw m))

end
end Cotorsion.GBC.BoundedGraph.Charts
