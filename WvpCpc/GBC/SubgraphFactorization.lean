import WvpCpc.GBC.SubgraphCharts
import WvpCpc.GBC.PresheafModule

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
noncomputable section

def factor (U f : M) := h.compose f (D.back U)

theorem factor_class {U f : M → M} (cu : h.ClassMap U) (cf : h.ClassMap f) :
    h.ClassMap (fun x => D.factor (U x) (f x)) := h.classMap_compose cf (cu.comp h D.back_class)

include sub in
theorem rep_graph {U : M} (hu : r U (smallSubsets h H I)) : IsGraph r (D.rep U) :=
  ((mem_objects h).1 (sub _ (D.chart _ hu).member)).2

include sub gH in
theorem inc_inj {U : M} (hu : r U (smallSubsets h H I)) : r (D.inc U) (graphInjections h (D.rep U) H) :=
  (D.chart _ hu).inject_to_graph gH (D.rep_graph sub hu) ((mem_smallSubsets h).1 hu).1

include sub in
theorem factor_inj {G U f : M} (gg : IsGraph r G) (hu : r U (smallSubsets h H I)) (ff : r f (graphInjections h G H))
    (image : SubsetOf r (h.range f) U) : r (D.factor U f) (graphInjections h G (D.rep U)) :=
  graphInjection_comp h gg (D.rep_graph sub hu) (map_to_induced h gg ff (fun x hx =>
    image _ (h.mem_range.2 ⟨x,h.entry_value ((mem_graphInjections h).1 ff).2.func hx⟩))) (D.chart _ hu).inject_back

theorem factor_expand {G U f : M} (hu : r U (smallSubsets h H I)) (ff : r f (graphInjections h G H))
    (image : SubsetOf r (h.range f) U) : h.compose (D.factor U f) (D.inc U) = f := by
  have fH := ((mem_graphInjections h).1 ff).2.func
  have fU := h.IsFunction_of_values fH (fun x hx => image _ (h.mem_range.2 ⟨x,h.entry_value fH hx⟩))
  have C := D.chart U hu
  have fK := h.compose_function fU C.back_func
  have inc := h.IsFunction_of_values C.forward_func (fun x hx => ((mem_smallSubsets h).1 hu).1 _ (h.value_mem C.forward_func hx))
  apply h.function_ext (h.compose_function fK inc) fH
  intro x hx
  rw [h.compose_value fK hx,h.compose_value fU hx,C.right_value (h.value_mem fU hx)]

theorem factor_identity {U : M} (hu : r U (smallSubsets h H I)) :
    D.factor U (D.inc U) = h.identity (h.first (D.rep U)) := (D.chart _ hu).left

theorem range_comp_subset {B C Z a f : M} (af : IsFunction r B C a) (ff : IsFunction r C Z f) :
    SubsetOf r (h.range (h.compose a f)) (h.range f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (FreeModule.word_range (h.compose_function af ff)).1 hy
  rw [h.compose_value af hx]
  exact h.mem_range.2 ⟨_,h.entry_value ff (h.value_mem af hx)⟩

include sub gH in
theorem factor_comp {B C a f : M} (mC : r C S) (mB : r B S)
    (af : r a (graphInjections h B C)) (ff : r f (graphInjections h C H)) :
    h.compose a (D.factor (h.range f) f) =
      h.compose (D.factor (h.range (h.compose a f)) (h.compose a f)) (D.factor (h.range f) (D.inc (h.range (h.compose a f)))) := by
  let U := h.range f
  let V := h.range (h.compose a f)
  have A := ((mem_graphInjections h).1 af).2.func
  have F := ((mem_graphInjections h).1 ff).2.func
  have AB := h.compose_function A F
  have hu := range_small h (sub _ mC) ff
  have hv := range_small h (sub _ mB) (graphInjection_comp h ((mem_objects h).1 (sub _ mB)).2 gH af ff)
  let K := D.chart U hu
  let L := D.chart V hv
  have fU := h.IsFunction_of_values F (fun x hx => h.mem_range.2 ⟨x,h.entry_value F hx⟩)
  have fV := h.IsFunction_of_values AB (fun x hx => h.mem_range.2 ⟨x,h.entry_value AB hx⟩)
  have vu : SubsetOf r V U := range_comp_subset A F
  have incU := h.IsFunction_of_values L.forward_func (fun x hx => vu _ (h.value_mem L.forward_func hx))
  have gU := h.compose_function fU K.back_func
  have gV := h.compose_function fV L.back_func
  have tr := h.compose_function incU K.back_func
  apply h.function_ext (h.compose_function A gU) (h.compose_function gV tr)
  intro x hx
  rw [h.compose_value A hx,h.compose_value fU (h.value_mem A hx),h.compose_value gV hx,
    h.compose_value incU (h.value_mem gV hx),h.compose_value fV hx,L.right_value (h.value_mem fV hx),h.compose_value A hx]

end
end Cotorsion.GBC.BoundedGraph.Charts
