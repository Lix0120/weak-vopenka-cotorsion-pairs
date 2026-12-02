import WvpCpc.GBC.CornerMaps
import WvpCpc.GBC.CornerRestriction

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (k : Coefficients h) {z : M}
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
noncomputable section

def encode {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) :=
  mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1

def decode (z U : M) := mapOfCode k (D.toCoordinates_spec F k z U).1

def reducedVector {U x : M} (mx : r x (F.obj (D.rep U))) (z : M) : Vector k (D.reducedBasis F z U) :=
  ⟨_,D.reducedDelta_mem F k z mx⟩

theorem reducedVector_base {U : M} (mz : r (D.baseValue F z U) (F.obj (D.rep U))) : D.reducedVector F k mz z=0 := Subtype.ext (if_pos rfl)

theorem reducedVector_basis {U : M} (i : Point (r:=r) (D.reducedBasis F z U)) :
    D.reducedVector F k ((D.mem_reducedBasis F).1 i.2).1 z=basisVector k i := Subtype.ext (if_neg ((D.mem_reducedBasis F).1 i.2).2)

theorem encode_basis {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (i : Point (r:=r) (D.reducedBasis F z U)) :
    D.encode F k sub gH mz hu (basisVector k i)=D.deltaVector F k hu ((D.mem_reducedBasis F).1 i.2).1-D.deltaVector F k hu (D.baseValue_mem F sub gH mz hu) :=
  Subtype.ext ((D.fromCoordinates_spec F k z sub gH mz hu).2 _ i.2)

theorem encode_reduced {U x : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (mx : r x (F.obj (D.rep U))) :
    D.encode F k sub gH mz hu (D.reducedVector F k mx z)=D.deltaVector F k hu mx-D.deltaVector F k hu (D.baseValue_mem F sub gH mz hu) := by
  by_cases e : x=D.baseValue F z U
  · subst x
    rw [D.reducedVector_base F k mx,map_zero,sub_self]
  · let i : Point (r:=r) (D.reducedBasis F z U) := ⟨x,(D.mem_reducedBasis F).2 ⟨mx,e⟩⟩
    rw [D.reducedVector_basis F k i,D.encode_basis F k sub gH mz hu i]

theorem decode_delta {U x : M} (hu : r U (smallSubsets h H I)) (mx : r x (F.obj (D.rep U))) :
    D.decode F k z U (D.deltaVector F k hu mx)=D.reducedVector F k mx z :=
  Subtype.ext (((D.toCoordinates_spec F k z U).2 _ (D.chart U hu).member x mx).trans (if_pos rfl))

theorem decode_encode {U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (v : Vector k (D.reducedBasis F z U)) :
    D.decode F k z U (D.encode F k sub gH mz hu v)=v := by
  apply LinearMap.congr_fun (((coded_mapOfCode k (D.toCoordinates_spec F k z U).1).comp k
    (coded_mapOfCode k (D.fromCoordinates_spec F k z sub gH mz hu).1)).ext k (coded_id k _) ?_) v
  intro i
  change D.decode F k z U (D.encode F k sub gH mz hu (basisVector k i))=basisVector k i
  rw [D.encode_basis F k sub gH mz hu i,map_sub,D.decode_delta F k hu,D.decode_delta F k hu,D.reducedVector_base,D.reducedVector_basis,sub_zero]

end
end Cotorsion.GBC.BoundedGraph.Charts
