import WvpCpc.GBC.GraphStageArrows

namespace Cotorsion.GBC.BoundedGraph.GlobalCharts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {I S : M}
variable (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
noncomputable section

include sub in
theorem arrow_identity {X U V : M} (gx : IsGraph r X) (hu : r U (smallSubsets h X I)) (_hv : r V (smallSubsets h X I))
    (_uv : SubsetOf r U V) : C.arrow X X (h.identity (h.first X)) U V=(C.chart X).factor V ((C.chart X).inc U) := by
  let D := C.chart X
  have fi := ((mem_graphInjections h).1 (D.inc_inj sub gx hu)).2.func
  have eq : h.compose (D.inc U) (h.identity (h.first X))=D.inc U := h.function_ext (h.compose_function fi (h.identity_function _)) fi
    (fun x hx => (h.compose_value fi hx).trans (h.identity_value (h.value_mem fi hx)))
  exact congrArg (fun a => h.compose a (D.back V)) eq

include sub in
theorem arrow_comp {X Y Z f g U V W : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gz : IsGraph r Z)
    (gf : IsGraphHom r X Y f) (gg : IsGraphHom r Y Z g)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h Y I)) (hw : r W (smallSubsets h Z I))
    (uv : SubsetOf r (h.image f U) V) (vw : SubsetOf r (h.image g V) W) :
    h.compose (C.arrow X Y f U V) (C.arrow Y Z g V W) = C.arrow X Z (h.compose f g) U W := by
  have xy := (C.arrow_hom sub gx gy gf hu hv uv).values (h:=h)
  have yz := (C.arrow_hom sub gy gz gg hv hw vw).values (h:=h)
  have xg := IsGraphHom.comp (h:=h) gx gz gf gg
  have uw : SubsetOf r (h.image (h.compose f g) U) W := by
    rw [image_comp (gf.values (h:=h)).1 ((mem_smallSubsets h).1 hu).1]
    exact fun x hx => vw x (image_subset_of_subset g uv x hx)
  have xz := (C.arrow_hom sub gx gz xg hu hw uw).values (h:=h)
  have cw := ((mem_graphInjections h).1 ((C.chart Z).inc_inj sub gz hw)).2
  apply h.function_ext (h.compose_function xy.1 yz.1) xz.1
  intro x hx
  rw [h.compose_value xy.1 hx]
  apply cw.inj _ (h.value_mem yz.1 (h.value_mem xy.1 hx)) _ (h.value_mem xz.1 hx)
  rw [C.arrow_value sub gy gg hv hw vw (h.value_mem xy.1 hx),C.arrow_value sub gx gf hu hv uv hx,
    C.arrow_value sub gx xg hu hw uw hx,h.compose_value (gf.values (h:=h)).1 (h.value_mem ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hu)).2.func hx)]

include sub in
theorem arrow_square {X Y f U V A B : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h X I)) (ha : r A (smallSubsets h Y I)) (hb : r B (smallSubsets h Y I))
    (uv : SubsetOf r U V) (ab : SubsetOf r A B) (ua : SubsetOf r (h.image f U) A) (vb : SubsetOf r (h.image f V) B) :
    h.compose ((C.chart X).factor V ((C.chart X).inc U)) (C.arrow X Y f V B) =
      h.compose (C.arrow X Y f U A) ((C.chart Y).factor B ((C.chart Y).inc A)) := by
  have xu : SubsetOf r (h.image (h.identity (h.first X)) U) V := (image_identity ((mem_smallSubsets h).1 hu).1).symm ▸ uv
  have ya : SubsetOf r (h.image (h.identity (h.first Y)) A) B := (image_identity ((mem_smallSubsets h).1 ha).1).symm ▸ ab
  have ff := (gf.values (h:=h)).1
  have left : h.compose (h.identity (h.first X)) f=f := h.function_ext (h.compose_function (h.identity_function _) ff) ff
    (fun x mx => (h.compose_value (h.identity_function _) mx).trans (congrArg (h.value f) (h.identity_value mx)))
  have right : h.compose f (h.identity (h.first Y))=f := h.function_ext (h.compose_function ff (h.identity_function _)) ff
    (fun x mx => (h.compose_value ff mx).trans (h.identity_value (h.value_mem ff mx)))
  rw [← C.arrow_identity sub gx hu hv uv,← C.arrow_identity sub gy ha hb ab,
    C.arrow_comp sub gx gx gy (IsGraphHom.id X gx) gf hu hv hb xu vb,
    C.arrow_comp sub gx gy gy gf (IsGraphHom.id Y gy) hu ha hb ua ya,left,right]

end
end Cotorsion.GBC.BoundedGraph.GlobalCharts
