import WvpCpc.GBC.GraphColimitComparison

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

include sub in
theorem expand {X Y f U V : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h Y I)) (uv : SubsetOf r (h.image f U) V) :
    h.compose (C.arrow X Y f U V) ((C.chart Y).inc V)=onChart C X f U := by
  have aa := (C.arrow_hom sub gx gy gf hu hv uv).values (h:=h)
  have bb := ((mem_graphInjections h).1 ((C.chart Y).inc_inj sub gy hv)).2.func
  have cc := ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hu)).2.func
  apply h.function_ext (h.compose_function aa.1 bb) (h.compose_function cc (gf.values (h:=h)).1)
  exact fun x hx => (h.compose_value aa.1 hx).trans ((C.arrow_value sub gx gf hu hv uv hx).trans (h.compose_value cc hx).symm)

include sub ip in
/-- Naturality of the comparison isomorphisms on bounded graphs. -/
theorem comparison_natural {X Y f : M} (mx : r X (objects h I)) (my : r Y (objects h I)) (gf : IsGraphHom r X Y f) :
    h.compose (B.colimitMap C (tag h X Y f)) (B.comparison C Y) = h.compose (B.comparison C X) (B.map X Y f) := by
  let D := B.stages C
  have gx := ((mem_objects h).1 mx).2
  have gy := ((mem_objects h).1 my).2
  let xy := B.colimitMap_linear C sub N ip gx gy gf
  obtain ⟨cx,ex⟩ := B.comparison_spec C sub N ip mx
  obtain ⟨cy,ey⟩ := B.comparison_spec C sub N ip my
  apply h.function_ext (h.compose_function xy.func cy.func) (h.compose_function cx.func (B.linear _ _ _ mx my gf).func)
  intro w mw
  obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mw
  let j := h.image f i
  have hj : r j (smallSubsets h Y I) := image_small_of_hom gf hi
  let U := (C.chart X).rep i
  let V := (C.chart Y).rep j
  have mU := sub _ ((C.chart X).chart _ hi).member
  have mV := sub _ ((C.chart Y).chart _ hj).member
  have uj : SubsetOf r (h.image f i) j := fun _ m => m
  have a := ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hi)).1
  have b := ((mem_graphInjections h).1 ((C.chart Y).inc_inj sub gy hj)).1
  have d := C.arrow_hom sub gx gy gf hi hj uj
  have lm := B.localMap_linear C sub gx gy gf hi hj uj
  have e := (B.comp _ _ _ _ _ mU mV my d b).trans ((congrArg (B.map U Y) (expand C sub gx gy gf hi hj uj)).trans
    (B.comp _ _ _ _ _ mU mx my a gf).symm)
  rw [h.compose_value xy.func mw,h.compose_value cx.func mw,ex _ hi _ hx,B.map_ι C sub N ip gx gy gf hi hx]
  change h.value (B.comparison C Y) (D.ι Y j (h.value (B.localMap C X Y f i j) x)) = _
  rw [ey _ hj _ (h.value_mem lm.func hx)]
  exact (h.compose_value lm.func hx).symm.trans ((congrArg (fun m => h.value m x) e).trans (h.compose_value (B.linear _ _ _ mU mx a).func hx))

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
