import WvpCpc.GBC.GlobalSubgraphCharts
import WvpCpc.GBC.ColimitUniversal
import WvpCpc.GBC.CountableModuleFunctor
import WvpCpc.GBC.SupportSections
import WvpCpc.GBC.SubgraphTails
import WvpCpc.GBC.NaturalPairing

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S)
noncomputable section

def stages : DirectFamily h where
  index H := smallSubsets h H I
  obj H U := B.obj ((C.chart H).rep U)
  map H U V := B.map ((C.chart H).rep U) ((C.chart H).rep V) ((C.chart H).factor V ((C.chart H).inc U))
  index_class := smallSubsets_class I
  obj_class n {_ _} cH cU := (C.rep_class cH cU).comp h (B.obj_class n)
  map_class {_ _ _} cH cU cV := B.map_class (C.rep_class cH cU) (C.rep_class cH cV)
    (h.classMap_compose (C.inc_class cH cU) (C.back_class cH cV))

variable (sub : SubsetOf r S (objects h I)) {H : M} (gH : IsGraph r H)

include sub gH in
theorem transition_injection {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    r ((C.chart H).factor V ((C.chart H).inc U)) (graphInjections h ((C.chart H).rep U) ((C.chart H).rep V)) :=
  (C.chart H).factor_inj sub ((C.chart H).rep_graph sub hu) hv ((C.chart H).inc_inj sub gH hu) (((C.chart H).chart _ hu).range_eq.symm ▸ uv)

include sub gH in
theorem stageDiagram (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p) : (B.stages C).Diagram R H := by
  let D := C.chart H
  have mC {U : M} (hu : r U (smallSubsets h H I)) := sub _ (D.chart _ hu).member
  have tr {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :=
    ((mem_graphInjections h).1 (transition_injection C sub gH hu hv uv)).1
  refine ⟨⟨h.emptySet,(mem_smallSubsets h).2 ⟨fun _ hx => (h.not_mem_empty _ hx).elim,h.identity h.emptySet,
    h.IsFunction_of_values (h.identity_function h.emptySet) (fun _ hx => (h.not_mem_empty _ hx).elim),fun _ hx => (h.not_mem_empty _ hx).elim⟩⟩,
    fun i hi j hj => ⟨_,unionPair_small N ip hi hj,fun _ hx => h.mem_unionPair.2 (Or.inl hx),fun _ hx => h.mem_unionPair.2 (Or.inr hx)⟩,
    fun _ hu => B.module _ (mC hu),fun _ hu _ hv uv => B.linear _ _ _ (mC hu) (mC hv) (tr hu hv uv),?_,?_⟩
  · intro U hu x hx
    change h.value (B.map (D.rep U) (D.rep U) (D.factor U (D.inc U))) x=x
    rw [D.factor_identity hu]
    exact (congrArg (fun f => h.value f x) (B.identity _ (mC hu))).trans (h.identity_value hx)
  · intro U hu V hv W hw uv vw x hx
    have f := B.linear _ _ _ (mC hu) (mC hv) (tr hu hv uv)
    change h.value (B.map (D.rep V) (D.rep W) (D.factor W (D.inc V)))
      (h.value (B.map (D.rep U) (D.rep V) (D.factor V (D.inc U))) x)=h.value (B.map (D.rep U) (D.rep W) (D.factor W (D.inc U))) x
    rw [← h.compose_value f.func hx,B.comp _ _ _ _ _ (mC hu) (mC hv) (mC hw) (tr hu hv uv) (tr hv hw vw),D.factor_chain hu hv hw uv vw]

include sub gH in
theorem stage_inclusions (mono : B.PreservesInjections) {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    Injection h ((B.stages C).obj H U 0) ((B.stages C).obj H V 0) ((B.stages C).map H U V) := by
  have m := (mem_graphInjections h).1 (transition_injection C sub gH hu hv uv)
  exact mono _ _ _ (sub _ ((C.chart H).chart _ hu).member) (sub _ ((C.chart H).chart _ hv).member) m.1 m.2

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
