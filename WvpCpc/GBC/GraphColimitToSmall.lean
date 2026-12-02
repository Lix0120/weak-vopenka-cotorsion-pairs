import WvpCpc.GBC.GraphColimitFunctor

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

/-- Restriction of f : X → Y to the representative of the subgraph on U. -/
def onChart (X f U : M) := h.compose ((C.chart X).inc U) f

theorem onChart_class {X f U : M → M} (cx : h.ClassMap X) (cf : h.ClassMap f) (cu : h.ClassMap U) :
    h.ClassMap (fun q => onChart C (X q) (f q) (U q)) := h.classMap_compose (C.inc_class cx cu) cf

include sub in
theorem onChart_hom {X Y f U : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f) (hu : r U (smallSubsets h X I)) :
    IsGraphHom r ((C.chart X).rep U) Y (onChart C X f U) :=
  IsGraphHom.comp ((C.chart X).rep_graph sub hu) gy ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hu)).1 gf

include sub in
theorem onChart_comp {X Y f U V : M} (gx : IsGraph r X) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h X I)) (uv : SubsetOf r U V) :
    h.compose ((C.chart X).factor V ((C.chart X).inc U)) (onChart C X f V) = onChart C X f U := by
  let D := C.chart X
  have fi := ((mem_graphInjections h).1 (D.inc_inj sub gx hu)).2.func
  have fj := ((mem_graphInjections h).1 (D.inc_inj sub gx hv)).2.func
  have a := ((mem_graphInjections h).1 (transition_injection C sub gx hu hv uv)).2.func
  have hm := D.inc_inj sub gx hu
  have e := D.factor_expand hv hm ((D.chart _ hu).range_eq.symm ▸ uv)
  have ff := (gf.values (h:=h)).1
  apply h.function_ext (h.compose_function a (h.compose_function fj ff)) (h.compose_function fi ff)
  intro x hx
  rw [h.compose_value a hx,h.compose_value fj (h.value_mem a hx),h.compose_value fi hx]
  exact congrArg (h.value f) ((h.compose_value a hx).symm.trans (congrArg (fun a => h.value a x) e))

include sub ip in
theorem to_bounded {X Y f : M} (gx : IsGraph r X) (my : r Y (objects h I)) (gf : IsGraphHom r X Y f) :
    ∃! a, Linear h (R 0) ((B.stages C).fields R X) (B.obj Y) a ∧ ∀ U, r U (smallSubsets h X I) →
      ∀ x, r x ((B.stages C).obj X U 0) → h.value a ((B.stages C).ι X U x)=h.value (B.map ((C.chart X).rep U) Y (onChart C X f U)) x := by
  let D := B.stages C
  let A := C.chart X
  let T := B.stageDiagram C sub gx N ip
  have gy := ((mem_objects h).1 my).2
  let g (U : M) := B.map (A.rep U) Y (onChart C X f U)
  have cg : h.ClassMap g := B.map_class A.rep_class (h.classMap_const _) (onChart_class C (h.classMap_const _) (h.classMap_const _) h.classMap_id)
  obtain ⟨_,s,_,ev,_⟩ := cg.onSet h (smallSubsets h X I)
  have lin (i : M) (hi : r i (smallSubsets h X I)) := B.linear _ _ _ (sub _ (A.chart i hi).member) my (onChart_hom C sub gx gy gf hi)
  have ls (i : M) (hi : r i (D.index X)) : Linear h (R 0) (D.obj X i) (B.obj Y) (h.value s i) := (ev _ hi).symm ▸ lin i hi
  have c (i : M) (hi : r i (D.index X)) (j : M) (hj : r j (D.index X)) (ij : SubsetOf r i j) (x : M) (hx : r x (D.obj X i 0)) :
      h.value (h.value s j) (h.value (D.map X i j) x)=h.value (h.value s i) x := by
    rw [ev _ hi,ev _ hj]
    let tr := ((mem_graphInjections h).1 (transition_injection C sub gx hi hj ij)).1
    have eq := (B.comp _ _ _ _ _ (sub _ (A.chart i hi).member) (sub _ (A.chart j hj).member) my tr (onChart_hom C sub gx gy gf hj)).trans
      (congrArg (B.map (A.rep i) Y) (onChart_comp C sub gx gf hi hj ij))
    exact (h.compose_value (T.linear _ hi _ hj ij).func hx).symm.trans (congrArg (fun a => h.value a x) eq)
  obtain ⟨a,⟨la,ea⟩,_⟩ := colimit_universal T ls c
  have e (i : M) (hi : r i (smallSubsets h X I)) (x : M) (hx : r x (D.obj X i 0)) : h.value a (D.ι X i x)=h.value (g i) x :=
    (congrArg (h.value a) (D.leg_value hx)).symm.trans ((h.compose_value (leg_linear T hi).func hx).symm.trans (congrArg (fun t => h.value t x) ((ea _ hi).trans (ev _ hi))))
  refine ⟨a,⟨la,e⟩,?_⟩
  rintro b ⟨lb,eb⟩
  apply h.function_ext lb.func la.func
  intro x mx
  obtain ⟨i,hi,y,my,rfl⟩ := D.mem_colimit.1 mx
  exact (eb _ hi _ my).trans (e _ hi _ my).symm

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
