import WvpCpc.GBC.GraphStageComparison

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily FreeModule InternalInteger.HomFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {I S : M}
variable (N : NaturalNumbers h) (B : ModuleFunctor h (InternalInteger.fields N) I) (C : GlobalCharts (h:=h) I S)
  (sub : SubsetOf r S (objects h I)) {p : M} (ip : Injection h (h.product N.set I) I p)
local notation "K" => Coefficients.integer N
local notation "R" => InternalInteger.fields N
local notation "E" => B.extension C sub N ip (InternalInteger.axioms N)
noncomputable section

include sub ip in
theorem combination_chart {X Y U q v : M} (mx : r X (objects h I)) (gy : IsGraph r Y)
    (hu : r U (smallSubsets h Y I)) (lq : Linear h (R 0) (B.obj X) ((E).obj X) q)
    (back : h.compose q (B.comparison C X)=h.identity (B.obj X 0))
    (mv : r v (coefficients K (graphHoms h X ((C.chart Y).rep U)))) :
    let Z := (C.chart Y).rep U
    let a := postcompose h X Z ((C.chart Y).inc U)
    let w := h.value (FreeModule.map K (graphHoms h X Z) (graphHoms h X Y) a) v
    h.compose (combination N (graphHoms h X Z) (B.obj X) (B.obj Z) (B.arrowTable N X Z) v) ((B.stages C).leg Y U) =
      h.compose q (combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) w) := by
  let Z := (C.chart Y).rep U
  let inc := (C.chart Y).inc U
  have gx := ((mem_objects h).1 mx).2
  have mz := sub _ ((C.chart Y).chart _ hu).member
  have gi := ((mem_graphInjections h).1 ((C.chart Y).inc_inj sub gy hu)).1
  have fa := postcompose_function h gx gy gi
  have lg := leg_linear (B.stageDiagram C sub gy N ip) hu
  apply naturality (B.arrowTable_linear N mx mz) ((E).arrowTable_linear N gx gy)
    (B.module _ mx) (B.module _ mz) ((E).module _ gx) ((E).module _ gy) fa lq lg _ mv
  intro f mf
  have gf := (mem_graphHoms h).1 mf
  have gp := IsGraphHom.comp (h:=h) gx gy gf gi
  rw [B.arrowTable_value N gf,postcompose_value h gf,(E).arrowTable_value N gp]
  exact B.inverse_chart_square C sub N ip mx gy hu lq back gf

include sub ip in
theorem countable_source_surjective (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt) (small : B.AlmostFull N)
    {X Y f : M} (mx : r X (objects h I)) (gy : IsGraph r Y) (lf : Linear h (R 0) ((E).obj X) ((E).obj Y) f) :
    ∃ v, r v (coefficients K (graphHoms h X Y)) ∧ combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) v=f := by
  let D := B.stages C
  have gx := ((mem_objects h).1 mx).2
  obtain ⟨q,lq,back,fore⟩ := B.comparison_inverse C sub N ip (InternalInteger.axioms N) mx
  obtain ⟨U,hu,t,lt,et⟩ := B.factors_through_stage C sub N ip ne mono lift mx gy (Linear.compose h (B.module _ mx) lq lf)
  let Z := (C.chart Y).rep U
  let inc := (C.chart Y).inc U
  have mz := sub _ ((C.chart Y).chart _ hu).member
  obtain ⟨v,⟨mv,ev⟩,_⟩ := B.bounded_unique_combination N small mx mz lt
  let a := postcompose h X Z inc
  have gi := ((mem_graphInjections h).1 ((C.chart Y).inc_inj sub gy hu)).1
  have fa := postcompose_function h gx gy gi
  let w := h.value (FreeModule.map K (graphHoms h X Z) (graphHoms h X Y) a) v
  have mw : r w (coefficients K (graphHoms h X Y)) := h.value_mem (map_linear K fa).func mv
  let g := combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) w
  have fg := ((E).arrowTable_linear N gx gy).linear_combination ((E).module _ gx) ((E).module _ gy) mw
  have eq : h.compose q g=h.compose q f := (B.combination_chart N C sub ip mx gy hu lq back mv).symm.trans
    ((congrArg (fun s => h.compose s (D.leg Y U)) ev).trans et)
  have cmp := (B.comparison_spec C sub N ip mx).1
  refine ⟨w,mw,?_⟩
  have final := congrArg (h.compose (B.comparison C X)) eq
  rw [← Model.compose_assoc_values cmp.func lq.func fg.func,← Model.compose_assoc_values cmp.func lq.func lf.func,fore] at final
  exact (Model.identity_compose_values fg.func).symm.trans (final.trans (Model.identity_compose_values lf.func))

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
