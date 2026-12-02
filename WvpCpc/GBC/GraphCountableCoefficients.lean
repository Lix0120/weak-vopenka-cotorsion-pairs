import WvpCpc.GBC.GraphSupportStage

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
theorem leg_injection (mono : B.PreservesInjections) {Y U : M} (gy : IsGraph r Y) (hu : r U (smallSubsets h Y I)) :
    Injection h ((B.stages C).obj Y U 0) ((B.stages C).colimit Y) ((B.stages C).leg Y U) := by
  let D := B.stages C
  let G := B.stageDiagram C sub gy N ip
  refine ⟨(leg_linear G hu).func,fun x mx y my eq => ι_injective G (fun _ ha _ hb ab => B.stage_inclusions C sub gy mono ha hb ab) hu mx my ?_⟩
  exact (D.leg_value mx).symm.trans (eq.trans (D.leg_value my))

include sub ip in
theorem countable_source_injective (mono : B.PreservesInjections) (small : B.AlmostFull N)
    {X Y : M} (mx : r X (objects h I)) (gy : IsGraph r Y) (v w : Vector K (graphHoms h X Y))
    (eq : combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) v.1 =
      combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) w.1) : v=w := by
  let D := B.stages C
  obtain ⟨q,lq,back,_⟩ := B.comparison_inverse C sub N ip (InternalInteger.axioms N) mx
  obtain ⟨U,hu,⟨a,ma,ea⟩,b,mb,eb⟩ := coefficient_stage K (C.chart Y) sub ip mx gy v w
  let Z := (C.chart Y).rep U
  let J := graphHoms h X Z
  let us := postcompose h X Z ((C.chart Y).inc U)
  let L := FreeModule.map K J (graphHoms h X Y) us
  have mz := sub _ ((C.chart Y).chart _ hu).member
  let F := B.arrowTable_linear N mx mz
  let ev := combination N J (B.obj X) (B.obj Z) (B.arrowTable N X Z)
  have la := F.linear_combination (B.module _ mx) (B.module _ mz) ma
  have lb := F.linear_combination (B.module _ mx) (B.module _ mz) mb
  have inj := B.leg_injection N C sub ip mono gy hu
  have ca := B.combination_chart N C sub ip mx gy hu lq back ma
  have cb := B.combination_chart N C sub ip mx gy hu lq back mb
  dsimp only at ca cb ea eb
  have lab : h.compose (ev a) (D.leg Y U)=h.compose (ev b) (D.leg Y U) := by
    rw [ca,cb,ea,eb,eq]
  have el : ev a=ev b := by
    apply h.function_ext la.func lb.func
    intro x mx
    apply inj.inj _ (h.value_mem la.func mx) _ (h.value_mem lb.func mx)
    exact (h.compose_value la.func mx).symm.trans ((congrArg (fun t => h.value t x) lab).trans (h.compose_value lb.func mx))
  obtain ⟨e,T⟩ := B.bounded_coordinates N small mx mz
  have same : a=b := (T.combination_inverse F (B.module _ mx) (B.module _ mz) ma).symm.trans
    ((congrArg (h.value e) el).trans (T.combination_inverse F (B.module _ mx) (B.module _ mz) mb))
  exact Subtype.ext (ea.symm.trans ((congrArg (h.value L) same).trans eb))

include sub ip in
theorem countable_source_unique (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt) (small : B.AlmostFull N)
    {X Y f : M} (mx : r X (objects h I)) (gy : IsGraph r Y) (lf : Linear h (R 0) ((E).obj X) ((E).obj Y) f) :
    ∃! v, r v (coefficients K (graphHoms h X Y)) ∧ combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y) v=f := by
  obtain ⟨v,mv,ev⟩ := B.countable_source_surjective N C sub ip ne mono lift small mx gy lf
  refine ⟨v,⟨mv,ev⟩,?_⟩
  rintro w ⟨mw,ew⟩
  exact congrArg Subtype.val (B.countable_source_injective N C sub ip mono small mx gy ⟨w,mw⟩ ⟨v,mv⟩ (ew.trans ev.symm))

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
