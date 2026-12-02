import WvpCpc.GBC.GraphArrowFamilies
import WvpCpc.GBC.GraphColimitLegs

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p) (ring : RingAxioms h R)
noncomputable section

include sub ip ring in
theorem comparison_inverse {X : M} (mx : r X (objects h I)) :
    ∃ q, Linear h (R 0) (B.obj X) ((B.stages C).fields R X) q ∧
      h.compose q (B.comparison C X)=h.identity (B.obj X 0) ∧
      h.compose (B.comparison C X) q=h.identity ((B.stages C).colimit X) := by
  let D := B.stages C
  have G := B.stageDiagram C sub ((mem_objects h).1 mx).2 N ip
  have mX := B.module _ mx
  have l := (B.comparison_spec C sub N ip mx).1
  obtain ⟨inj,surj⟩ := B.comparison_bijection C sub N ip mx
  obtain ⟨q,⟨lq,eq⟩,_⟩ := Linear.factor_of_range mX (DirectFamily.module G ring) (Linear.identity h _ mX) l inj (fun x m =>
    by rw [h.identity_value m]; exact surj.onto x m)
  refine ⟨q,lq,eq,h.function_ext (h.compose_function l.func lq.func) (h.identity_function _) ?_⟩
  intro x mx
  have m := h.value_mem l.func mx
  rw [h.compose_value l.func mx,h.identity_value (show r x (D.colimit X) from mx)]
  apply inj.inj _ (h.value_mem lq.func m) _ mx
  exact (h.compose_value lq.func m).symm.trans ((congrArg (fun t => h.value t (h.value (B.comparison C X) x)) eq).trans (h.identity_value m))

include sub ip in
theorem inverse_chart_square {X Y U q f : M} (mx : r X (objects h I)) (gy : IsGraph r Y)
    (hu : r U (smallSubsets h Y I)) (lq : Linear h (R 0) (B.obj X) ((B.stages C).fields R X) q)
    (back : h.compose q (B.comparison C X)=h.identity (B.obj X 0))
    (gf : IsGraphHom r X ((C.chart Y).rep U) f) :
    h.compose (B.map X ((C.chart Y).rep U) f) ((B.stages C).leg Y U)=
      h.compose q (B.colimitMap C (tag h X Y (h.compose f ((C.chart Y).inc U)))) := by
  let D := B.stages C
  let Z := (C.chart Y).rep U
  let k := (C.chart Y).inc U
  have mz := sub _ ((C.chart Y).chart _ hu).member
  have gx := ((mem_objects h).1 mx).2
  have gz := ((mem_objects h).1 mz).2
  have gk := ((mem_graphInjections h).1 ((C.chart Y).inc_inj sub gy hu)).1
  have lf := B.linear _ _ _ mx mz gf
  have ef := B.colimitMap_linear C sub N ip gx gz gf
  have cmp := (B.comparison_spec C sub N ip mx).1
  have cmpz := (B.comparison_spec C sub N ip mz).1
  have lg := leg_linear (B.stageDiagram C sub gy N ip) hu
  rw [← B.colimitMap_comp C sub N ip gx gz gy gf gk,← B.comparison_leg C sub N ip gy hu]
  rw [← Model.compose_assoc_values ef.func cmpz.func lg.func,
    B.comparison_natural C sub N ip mx mz gf]
  rw [Model.compose_assoc_values cmp.func lf.func lg.func,← Model.compose_assoc_values lq.func cmp.func (h.compose_function lf.func lg.func),back]
  exact (Model.identity_compose_values (h.compose_function lf.func lg.func)).symm

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
