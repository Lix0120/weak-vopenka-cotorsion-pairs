import WvpCpc.GBC.GraphStageComposition

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I S : M}
variable (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S) (sub : SubsetOf r S (objects h I))
noncomputable section

def localMap (X Y f U V : M) := B.map ((C.chart X).rep U) ((C.chart Y).rep V) (C.arrow X Y f U V)

theorem localMap_class {X Y f U V : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) (cu : h.ClassMap U) (cv : h.ClassMap V) :
    h.ClassMap (fun p => B.localMap C (X p) (Y p) (f p) (U p) (V p)) :=
  B.map_class (C.rep_class cx cu) (C.rep_class cy cv) (C.arrow_class cx cy cf cu cv)

include sub in
theorem localMap_linear {X Y f U V : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h Y I)) (uv : SubsetOf r (h.image f U) V) :
    Linear h (R 0) ((B.stages C).obj X U) ((B.stages C).obj Y V) (B.localMap C X Y f U V) :=
  B.linear _ _ _ (sub _ ((C.chart X).chart _ hu).member) (sub _ ((C.chart Y).chart _ hv).member) (C.arrow_hom sub gx gy gf hu hv uv)

include sub in
theorem localMap_square {X Y f U V A E : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h X I)) (ha : r A (smallSubsets h Y I)) (he : r E (smallSubsets h Y I))
    (uv : SubsetOf r U V) (ae : SubsetOf r A E) (ua : SubsetOf r (h.image f U) A) (ve : SubsetOf r (h.image f V) E)
    {x : M} (mx : r x ((B.stages C).obj X U 0)) :
    h.value (B.localMap C X Y f V E) (h.value ((B.stages C).map X U V) x) =
      h.value ((B.stages C).map Y A E) (h.value (B.localMap C X Y f U A) x) := by
  have mK {T U : M} (mu : r U (smallSubsets h T I)) := sub _ ((C.chart T).chart _ mu).member
  have tr := ((mem_graphInjections h).1 (transition_injection C sub gx hu hv uv)).1
  have tr' := ((mem_graphInjections h).1 (transition_injection C sub gy ha he ae)).1
  have l := C.arrow_hom sub gx gy gf hu ha ua
  have l' := C.arrow_hom sub gx gy gf hv he ve
  have e := (B.comp _ _ _ _ _ (mK hu) (mK hv) (mK he) tr l').trans
    ((congrArg (B.map ((C.chart X).rep U) ((C.chart Y).rep E)) (C.arrow_square sub gx gy gf hu hv ha he uv ae ua ve)).trans
      (B.comp _ _ _ _ _ (mK hu) (mK ha) (mK he) l tr').symm)
  exact (h.compose_value (B.linear _ _ _ (mK hu) (mK hv) tr).func mx).symm.trans
    ((congrArg (fun p => h.value p x) e).trans (h.compose_value (B.linear _ _ _ (mK hu) (mK ha) l).func mx))

def localValue (X Y f U x : M) := (B.stages C).ι Y (h.image f U) (h.value (B.localMap C X Y f U (h.image f U)) x)

theorem localValue_class {X Y f U x : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) (cu : h.ClassMap U) (cv : h.ClassMap x) :
    h.ClassMap (fun p => B.localValue C (X p) (Y p) (f p) (U p) (x p)) :=
  (B.stages C).ι_class cy (h.classMap_image cf cu) ((B.localMap_class C cx cy cf cu (h.classMap_image cf cu)).apply h cv)

def mapValue (X Y f : M) := descend (h:=h) (B.localValue C X Y f)

private def graphMapValue (p : M) := B.mapValue C (h.first (h.first p)) (h.first (h.second (h.first p))) (h.second (h.second (h.first p))) (h.second p)

private theorem graphMapValue_class : h.ClassMap (B.graphMapValue C) :=
  B.localValue_class C (h.classMap_first.comp h h.classMap_first) ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_first)
    ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_second)
    ((h.classMap_second.comp h chosenMember_class).comp h h.classMap_first) ((h.classMap_second.comp h chosenMember_class).comp h h.classMap_second)

def colimitMap (p : M) := h.table _ (B.graphMapValue_class C) p ((B.stages C).colimit (h.first p))

theorem colimitMap_class : h.ClassMap (B.colimitMap C) := (B.graphMapValue_class C).table h (h.classMap_first.comp h (B.stages C).colimit_class)

theorem colimitMap_value {X Y f x : M} (mx : r x ((B.stages C).colimit X)) :
    h.value (B.colimitMap C (tag h X Y f)) x=B.mapValue C X Y f x := by
  have m : r x ((B.stages C).colimit (h.first (tag h X Y f))) := by simpa [tag] using mx
  rw [colimitMap,h.table_val _ _ _ _ m]
  simp only [graphMapValue,tag,h.first_pair,h.second_pair]

variable (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
include sub ip

theorem map_ι {X Y f U x : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
    (hu : r U (smallSubsets h X I)) (mx : r x ((B.stages C).obj X U 0)) :
    h.value (B.colimitMap C (tag h X Y f)) ((B.stages C).ι X U x)=B.localValue C X Y f U x := by
  let D := B.stages C
  let A := B.stageDiagram C sub gx N ip
  let E := B.stageDiagram C sub gy N ip
  rw [B.colimitMap_value C (D.ι_mem hu mx)]
  apply descend_ι A _ hu mx
  intro i hi j hj ij v mv
  have fi := image_small_of_hom gf hi
  have fj := image_small_of_hom gf hj
  have id' (a : M) : SubsetOf r a a := fun _ m => m
  have lij := image_subset_of_subset (h:=h) f ij
  have lin := B.localMap_linear C sub gx gy gf hi fi (id' _)
  change D.ι Y (h.image f j) (h.value (B.localMap C X Y f j (h.image f j)) _) = _
  rw [B.localMap_square C sub gx gy gf hi hj fi fj ij lij (id' _) (id' _) mv]
  exact ι_map E fi fj lij (h.value_mem lin.func mv)

theorem colimitMap_linear {X Y f : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f) :
    Linear h (R 0) ((B.stages C).fields R X) ((B.stages C).fields R Y) (B.colimitMap C (tag h X Y f)) := by
  let D := B.stages C
  let A := B.stageDiagram C sub gx N ip
  let E := B.stageDiagram C sub gy N ip
  let g := B.colimitMap C (tag h X Y f)
  have lin {i : M} (hi : r i (smallSubsets h X I)) := B.localMap_linear C sub gx gy gf hi (image_small_of_hom gf hi) (fun _ m => m)
  obtain ⟨bound,ff,_⟩ := h.table_function (B.graphMapValue_class C) (tag h X Y f) (D.colimit (h.first (tag h X Y f)))
  have func : IsFunction r (D.colimit X) (D.colimit Y) g := by
    have ft : IsFunction r (D.colimit X) bound g := by simpa [g,colimitMap,tag] using ff
    apply h.IsFunction_of_values ft
    intro w mw
    obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mw
    rw [show h.value g (D.ι X i x)=_ from B.map_ι C sub N ip gx gy gf hi mx]
    exact D.ι_mem (image_small_of_hom gf hi) (h.value_mem (lin hi).func mx)
  refine ⟨func,?_,?_⟩
  · intro u mu v mv
    obtain ⟨i,hi,x,mx,y,my,rfl,rfl⟩ := jointly A mu mv
    change h.value g (h.bin (D.add X) _ _)=h.bin (D.add Y) _ _
    rw [add_ι A hi mx my,B.map_ι C sub N ip gx gy gf hi (h.bin_mem (A.module _ hi).add_func mx my),
      B.map_ι C sub N ip gx gy gf hi mx,B.map_ι C sub N ip gx gy gf hi my]
    exact (congrArg (D.ι Y (h.image f i)) ((lin hi).map_add _ mx _ my)).trans
      (add_ι E (image_small_of_hom gf hi) (h.value_mem (lin hi).func mx) (h.value_mem (lin hi).func my)).symm
  · intro a ma u mu
    obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mu
    change h.value g (h.bin (D.smul R X) a _)=h.bin (D.smul R Y) a _
    rw [smul_ι A hi ma mx,B.map_ι C sub N ip gx gy gf hi (h.bin_mem (A.module _ hi).smul_func ma mx),
      B.map_ι C sub N ip gx gy gf hi mx]
    exact (congrArg (D.ι Y (h.image f i)) ((lin hi).map_smul _ ma _ mx)).trans
      (smul_ι E (image_small_of_hom gf hi) ma (h.value_mem (lin hi).func mx)).symm

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
