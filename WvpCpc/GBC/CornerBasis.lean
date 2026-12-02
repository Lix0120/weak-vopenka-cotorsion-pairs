import WvpCpc.GBC.GraphModuleEvaluation
import WvpCpc.GBC.SupportSections
import WvpCpc.GBC.PresheafGluing

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (F : Presheaf h)
noncomputable section

def baseValue (z U : M) := F.pull (D.inc U) z
def point (U V x : M) := F.pull (D.factor V (D.inc U)) x

private theorem pull_class {a x : M → M} (ca : h.ClassMap a) (cx : h.ClassMap x) : h.ClassMap (fun p => F.pull (a p) (x p)) := by
  simpa only [Function.comp_def,h.first_pair,h.second_pair] using (ca.pair h cx).comp h F.pull_class

theorem baseValue_class (z : M) : h.ClassMap (D.baseValue F z) := pull_class F D.inc_class (h.classMap_const _)

theorem point_class {U V x : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) (cx : h.ClassMap x) :
    h.ClassMap (fun p => D.point F (U p) (V p) (x p)) := pull_class F (D.factor_class cv (cu.comp h D.inc_class)) cx

private theorem notBase_class (z : M) : {p | h.second p≠D.baseValue F z (h.first p)} ∈ classes :=
  h.class_neg (h.classMap_second.equalizer h (h.classMap_first.comp h (D.baseValue_class F z)))

/-- F(rep U) with the distinguished restriction of the global element removed. -/
def reducedBasis (z U : M) := h.classSection (D.notBase_class F z) U (F.obj (D.rep U))
theorem reducedBasis_class (z : M) : h.ClassMap (D.reducedBasis F z) :=
  h.classMap_classSection (D.notBase_class F z) h.classMap_id (D.rep_class.comp h F.obj_class)
theorem mem_reducedBasis {z U x : M} : r x (D.reducedBasis F z U) ↔ r x (F.obj (D.rep U)) ∧ x≠D.baseValue F z U := by
  simp [reducedBasis,h.mem_classSection]

variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
include sub gH in
theorem baseValue_mem {z U : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) : r (D.baseValue F z U) (F.obj (D.rep U)) :=
  F.mem (D.rep_graph sub hu) gH (D.inc_inj sub gH hu) mz

include sub gH in
theorem point_mem {U V x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) (mx : r x (F.obj (D.rep V))) :
    r (D.point F U V x) (F.obj (D.rep U)) :=
  F.mem (D.rep_graph sub hu) (D.rep_graph sub hv) (D.factor_inj sub (D.rep_graph sub hu) hv (D.inc_inj sub gH hu) ((D.chart _ hu).range_eq.symm ▸ uv)) mx

include sub gH in
theorem point_reduced {z U V x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V)
    (mx : r x (D.reducedBasis F z V)) :
    D.point F U V x=D.baseValue F z U ∨ r (D.point F U V x) (D.reducedBasis F z U) := by
  by_cases e : D.point F U V x = D.baseValue F z U
  · exact Or.inl e
  · exact Or.inr ((D.mem_reducedBasis F).2 ⟨D.point_mem F sub gH hu hv uv ((D.mem_reducedBasis F).1 mx).1,e⟩)

include sub gH in
theorem point_base {z U V : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    D.point F U V (D.baseValue F z V)=D.baseValue F z U := by
  have ran := (show SubsetOf r (h.range (D.inc U)) V from (D.chart _ hu).range_eq.symm ▸ uv)
  exact (F.comp (D.factor_inj sub (D.rep_graph sub hu) hv (D.inc_inj sub gH hu) ran) (D.inc_inj sub gH hv) mz).trans
    (congrArg (fun a => F.pull a z) (D.factor_expand hv (D.inc_inj sub gH hu) ran))

include sub gH in
theorem point_comp {U V W x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (hw : r W (smallSubsets h H I))
    (uv : SubsetOf r U V) (vw : SubsetOf r V W) (mx : r x (F.obj (D.rep W))) :
    D.point F U V (D.point F V W x)=D.point F U W x := by
  have arrow {A B : M} (ha : r A (smallSubsets h H I)) (hb : r B (smallSubsets h H I)) (ab : SubsetOf r A B) :=
    D.factor_inj sub (D.rep_graph sub ha) hb (D.inc_inj sub gH ha) ((D.chart _ ha).range_eq.symm ▸ ab)
  exact (F.comp (arrow hu hv uv) (arrow hv hw vw) mx).trans (congrArg (fun a => F.pull a x) (D.factor_chain hu hv hw uv vw))

include sub in
theorem point_self {U x : M} (hu : r U (smallSubsets h H I)) (mx : r x (F.obj (D.rep U))) : D.point F U U x = x := by
  rw [point,D.factor_identity hu]
  exact F.id (D.rep_graph sub hu) mx

end
end Cotorsion.GBC.BoundedGraph.Charts
