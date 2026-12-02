import WvpCpc.GBC.GraphCompleteTest

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

include sub in
private theorem onChart_injective {Y W T U f : M} (gy : IsGraph r Y) (gf : IsGraphHom r Y T f) (hu : r U (smallSubsets h Y I))
    (uw : SubsetOf r U W) (sep : ∀ x, r x W → ∀ y, r y W → h.value f x=h.value f y → x=y) :
    Injection h (h.first ((C.chart Y).rep U)) (h.first T) (onChart C Y f U) := by
  let D := C.chart Y
  have inc := ((mem_graphInjections h).1 (D.inc_inj sub gy hu)).2
  refine ⟨h.compose_function inc.func (gf.values (h:=h)).1,?_⟩
  intro x mx y my e
  have eq := (h.compose_value inc.func mx).symm.trans (e.trans (h.compose_value inc.func my))
  exact inc.inj x mx y my (sep _ (uw _ (h.value_mem (D.chart _ hu).forward_func mx)) _ (uw _ (h.value_mem (D.chart _ hu).forward_func my)) eq)

include sub ip in
/-- Przeździecki's countable-source factorization. The source is in the bounded graph category and the target graph is arbitrary. -/
theorem factors_through_stage (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt)
    {X Y f : M} (mX : r X (objects h I)) (gy : IsGraph r Y) (lf : Linear h (R 0) (B.obj X) ((B.stages C).fields R Y) f) :
    ∃ U, r U (smallSubsets h Y I) ∧ ∃ l, Linear h (R 0) (B.obj X) ((B.stages C).obj Y U) l ∧ h.compose l ((B.stages C).leg Y U)=f := by
  let D := B.stages C
  let G := B.stageDiagram C sub gy N ip
  obtain ⟨t,mt,lift⟩ := lift X mX
  obtain ⟨U,hu,b,mb,bt⟩ := D.mem_colimit.1 (h.value_mem lf.func mt)
  have leg : Injection h (D.obj Y U 0) (D.colimit Y) (D.leg Y U) := by
    refine ⟨(leg_linear G hu).func,fun x mx y my eq => ι_injective G (fun _ ha _ hb ab => B.stage_inclusions C sub gy mono ha hb ab) hu mx my ?_⟩
    exact (D.leg_value mx).symm.trans (eq.trans (D.leg_value my))
  refine ⟨U,hu,?_⟩
  apply ExistsUnique.exists
  apply Linear.factor_of_range (B.module _ mX) (G.module _ hu) lf (leg_linear G hu) leg
  intro x mx
  obtain ⟨V,hv,v,mv,eqv⟩ := D.mem_colimit.1 (h.value_mem lf.func mx)
  obtain ⟨W,hw,uw,vw⟩ := G.directed _ hu _ hv
  obtain ⟨s,gs,inj⟩ := separates_stage gy ne hw
  let Q := completeGraph h I
  have mq : r Q (objects h I) := completeGraph_mem_objects I
  have gq := ((mem_objects h).1 mq).2
  obtain ⟨a,⟨la,ea⟩,_⟩ := B.to_bounded C sub N ip gy mq gs
  let k := onChart C Y s U
  have mU := sub _ ((C.chart Y).chart _ hu).member
  have ku := onChart_hom C sub gy gq gs hu
  have ik := onChart_injective C sub gy gs hu uw inj
  have la' := lf.compose h (B.module _ mX) la
  obtain ⟨l,ll,el⟩ := lift _ _ k mU mq ku ik _ la' ⟨b,mb,by
    rw [h.compose_value lf.func mt,bt]
    exact (ea U hu b mb).symm⟩
  have ml := h.value_mem ll.func mx
  have ex : h.value a (D.ι Y U (h.value l x))=h.value a (h.value f x) :=
    (ea U hu _ ml).trans ((h.compose_value ll.func mx).symm.trans ((congrArg (fun t => h.value t x) el).trans (h.compose_value lf.func mx)))
  let u' := h.value (D.map Y U W) (h.value l x)
  let v' := h.value (D.map Y V W) v
  have mu' : r u' (D.obj Y W 0) := h.value_mem (G.linear _ hu _ hw uw).func ml
  have mv' : r v' (D.obj Y W 0) := h.value_mem (G.linear _ hv _ hw vw).func mv
  have eu : D.ι Y W u'=D.ι Y U (h.value l x) := ι_map G hu hw uw ml
  have ev : D.ι Y W v'=h.value f x := (ι_map G hv hw vw mv).trans eqv.symm
  have injW := mono _ _ _ (sub _ ((C.chart Y).chart _ hw).member) mq (onChart_hom C sub gy gq gs hw)
    (onChart_injective C sub gy gs hw (fun _ m => m) inj)
  have eq' : u'=v' := injW.inj _ mu' _ mv' ((ea _ hw _ mu').symm.trans ((congrArg (h.value a) eu).trans
    (ex.trans ((congrArg (h.value a) ev).symm.trans (ea _ hw _ mv')))))
  exact ⟨_,ml,(D.leg_value ml).trans (eu.symm.trans ((congrArg (D.ι Y W) eq').trans ev))⟩

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
