import WvpCpc.GBC.GraphColimitMaps

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

include sub ip in
theorem colimitMap_id {X : M} (gx : IsGraph r X) :
    B.colimitMap C (BoundedGraph.identity h X)=h.identity ((B.stages C).colimit X) := by
  let D := B.stages C
  let A := B.stageDiagram C sub gx N ip
  let idf := h.identity (h.first X)
  have gid := IsGraphHom.id (h:=h) X gx
  apply h.function_ext (B.colimitMap_linear C sub N ip gx gx gid).func (h.identity_function _)
  intro w mw
  obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mw
  rw [h.identity_value mw]
  change h.value (B.colimitMap C (tag h X X idf)) (D.ι X i x)=D.ι X i x
  rw [B.map_ι C sub N ip gx gx gid hi mx]
  have im : h.image idf i=i := image_identity ((mem_smallSubsets h).1 hi).1
  unfold localValue
  rw [im]
  have e : B.localMap C X X idf i i=D.map X i i :=
    congrArg (B.map ((C.chart X).rep i) ((C.chart X).rep i)) (C.arrow_identity sub gx hi hi (fun _ m => m))
  rw [e,A.identity _ hi _ mx]

include sub ip in
theorem colimitMap_comp {X Y Z f g : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gz : IsGraph r Z)
    (gf : IsGraphHom r X Y f) (gg : IsGraphHom r Y Z g) :
    h.compose (B.colimitMap C (tag h X Y f)) (B.colimitMap C (tag h Y Z g))=B.colimitMap C (tag h X Z (h.compose f g)) := by
  let D := B.stages C
  have xz := IsGraphHom.comp (h:=h) gx gz gf gg
  have xy := B.colimitMap_linear C sub N ip gx gy gf
  apply h.function_ext (h.compose_function xy.func (B.colimitMap_linear C sub N ip gy gz gg).func)
    (B.colimitMap_linear C sub N ip gx gz xz).func
  intro w mw
  obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mw
  let j := h.image f i
  let l := h.image g j
  have hj : r j (smallSubsets h Y I) := image_small_of_hom gf hi
  have hl : r l (smallSubsets h Z I) := image_small_of_hom gg hj
  have id' (a : M) : SubsetOf r a a := fun _ m => m
  have mC {W u : M} (hu : r u (smallSubsets h W I)) := sub _ ((C.chart W).chart _ hu).member
  have L := B.localMap_linear C sub gx gy gf hi hj (id' j)
  have e := (B.comp _ _ _ _ _ (mC hi) (mC hj) (mC hl) (C.arrow_hom sub gx gy gf hi hj (id' j))
    (C.arrow_hom sub gy gz gg hj hl (id' l))).trans (congrArg (B.map ((C.chart X).rep i) ((C.chart Z).rep l))
      (C.arrow_comp sub gx gy gz gf gg hi hj hl (id' j) (id' l)))
  rw [h.compose_value xy.func mw,B.map_ι C sub N ip gx gy gf hi mx,B.map_ι C sub N ip gx gz xz hi mx]
  change h.value (B.colimitMap C (tag h Y Z g)) (D.ι Y j (h.value (B.localMap C X Y f i j) x))=_
  rw [B.map_ι C sub N ip gy gz gg hj (h.value_mem L.func mx)]
  unfold localValue
  rw [image_comp (gf.values (h:=h)).1 ((mem_smallSubsets h).1 hi).1]
  apply congrArg (D.ι Z l)
  exact (h.compose_value L.func mx).symm.trans (congrArg (fun v => h.value v x) e)

/-- The extension of a bounded graph functor to all graphs in the GBC model. -/
def extension (ring : RingAxioms h R) : GraphModuleFunctor h R where
  obj := (B.stages C).fields R
  arrow := B.colimitMap C
  obj_class := (B.stages C).fields_class R
  arrow_class := B.colimitMap_class C
  module _ gx := DirectFamily.module (B.stageDiagram C sub gx N ip) ring
  linear _ _ _ gx gy gf := B.colimitMap_linear C sub N ip gx gy gf
  identity _ gx := B.colimitMap_id C sub N ip gx
  comp _ _ _ _ _ gx gy gz gf gg := B.colimitMap_comp C sub N ip gx gy gz gf gg

include sub ip in
theorem colimitMap_injection (mono : B.PreservesInjections) {X Y f : M} (gx : IsGraph r X) (gy : IsGraph r Y)
    (gf : IsGraphHom r X Y f) (jf : Injection h (h.first X) (h.first Y) f) :
    Injection h ((B.stages C).colimit X) ((B.stages C).colimit Y) (B.colimitMap C (tag h X Y f)) := by
  let D := B.stages C
  let A := B.stageDiagram C sub gx N ip
  let E := B.stageDiagram C sub gy N ip
  refine ⟨(B.colimitMap_linear C sub N ip gx gy gf).func,?_⟩
  intro u mu v mv eq
  obtain ⟨i,hi,x,mx,y,my,rfl,rfl⟩ := jointly A mu mv
  let j := h.image f i
  have hj : r j (smallSubsets h Y I) := image_small_of_hom gf hi
  have ij : SubsetOf r (h.image f i) j := fun _ m => m
  have lin := B.localMap_linear C sub gx gy gf hi hj ij
  have inj := mono _ _ _ (sub _ ((C.chart X).chart _ hi).member) (sub _ ((C.chart Y).chart _ hj).member)
    (C.arrow_hom sub gx gy gf hi hj ij) (C.arrow_injective sub gx gy gf hi hj ij jf)
  rw [B.map_ι C sub N ip gx gy gf hi mx,B.map_ι C sub N ip gx gy gf hi my] at eq
  have ee := ι_injective E (fun _ ha _ hb ab => B.stage_inclusions C sub gy mono ha hb ab) hj (h.value_mem lin.func mx) (h.value_mem lin.func my) eq
  exact congrArg (D.ι X i) (inj.inj x mx y my ee)

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
