import WvpCpc.GBC.GraphColimitNaturality

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

include sub ip in
theorem comparison_leg {Y U : M} (gy : IsGraph r Y) (hu : r U (smallSubsets h Y I)) :
    h.compose (B.comparison C ((C.chart Y).rep U)) ((B.stages C).leg Y U)=
      B.colimitMap C (tag h ((C.chart Y).rep U) Y ((C.chart Y).inc U)) := by
  let D := B.stages C
  let A := C.chart Y
  let X := A.rep U
  let f := A.inc U
  let gy' := B.stageDiagram C sub gy N ip
  have mx := sub _ (A.chart U hu).member
  have gx := A.rep_graph sub hu
  obtain ⟨gf,inj⟩ := (mem_graphInjections h).1 (A.inc_inj sub gy hu)
  obtain ⟨cmp,ev⟩ := B.comparison_spec C sub N ip mx
  have leg := leg_linear gy' hu
  apply h.function_ext (h.compose_function cmp.func leg.func) (B.colimitMap_linear C sub N ip gx gy gf).func
  intro z mz
  obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mz
  let A' := C.chart X
  let W := h.image f i
  have hw : r W (smallSubsets h Y I) := image_small_of_hom gf hi
  have ww : SubsetOf r (h.image f i) W := fun _ m => m
  have wu : SubsetOf r W U := by
    intro y my
    obtain ⟨d,md,rfl⟩ := h.mem_image.1 my
    exact h.value_mem (A.chart U hu).forward_func (((mem_smallSubsets h).1 hi).1 _ md)
  let a := C.arrow X Y f i W
  let t := A.factor U (A.inc W)
  have ma := C.arrow_hom sub gx gy gf hi hw ww
  have mt := ((mem_graphInjections h).1 (transition_injection C sub gy hw hu wu)).1
  have ai := (mem_graphInjections h).1 (A'.inc_inj sub gx hi)
  have ea := A.factor_expand hu (A.inc_inj sub gy hw) ((A.chart _ hw).range_eq.symm ▸ wu)
  have q : h.compose a t=A'.inc i := by
    have fa := (ma.values (h:=h)).1
    have ft := (mt.values (h:=h)).1
    apply h.function_ext (h.compose_function fa ft) ai.2.func
    intro v mv
    rw [h.compose_value fa mv]
    have m := h.value_mem fa mv
    apply inj.inj _ (h.value_mem ft m) _ (h.value_mem ai.2.func mv)
    exact (h.compose_value ft m).symm.trans ((congrArg (fun k => h.value k (h.value a v)) ea).trans
      (C.arrow_value sub gx gf hi hw ww mv))
  have iw := sub _ (A.chart W hw).member
  have ii := sub _ (A'.chart i hi).member
  have lm := B.linear _ _ _ ii iw ma
  have lb := B.linear _ _ _ ii mx ai.1
  have comp := (B.comp _ _ _ _ _ ii iw mx ma mt).trans (congrArg (B.map (A'.rep i) X) q)
  have fvalue : h.value (D.map Y W U) (h.value (B.localMap C X Y f i W) x)=h.value (B.map (A'.rep i) X (A'.inc i)) x :=
    (h.compose_value lm.func hx).symm.trans (congrArg (fun m => h.value m x) comp)
  rw [h.compose_value cmp.func (D.ι_mem hi hx),ev i hi x hx,D.leg_value (h.value_mem lb.func hx),B.map_ι C sub N ip gx gy gf hi hx]
  change D.ι Y U (h.value (B.map (A'.rep i) X (A'.inc i)) x)=D.ι Y W (h.value (B.localMap C X Y f i W) x)
  rw [← fvalue]
  exact ι_map gy' hw hu wu (h.value_mem lm.func hx)

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
