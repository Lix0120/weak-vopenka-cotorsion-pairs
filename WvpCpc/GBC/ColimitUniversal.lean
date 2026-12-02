import WvpCpc.GBC.ColimitModule

namespace Cotorsion.GBC.InternalModule.DirectFamily
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (D : DirectFamily h)
noncomputable section

private def legValue (p : M) := D.ι (h.first (h.first p)) (h.second (h.first p)) (h.second p)
private theorem legValue_class : h.ClassMap D.legValue := D.ι_class (h.classMap_first.comp h h.classMap_first)
  (h.classMap_first.comp h h.classMap_second) h.classMap_second

def leg (t i : M) := h.table _ D.legValue_class (h.opair t i) (D.obj t i 0)

theorem leg_class {t i : M → M} (ct : h.ClassMap t) (ci : h.ClassMap i) : h.ClassMap (fun p => D.leg (t p) (i p)) :=
  D.legValue_class.table_params h (ct.pair h ci) (D.obj_class 0 ct ci)

theorem leg_value {t i x : M} (hx : r x (D.obj t i 0)) : h.value (D.leg t i) x=D.ι t i x := by
  simp only [leg,h.table_val _ _ _ _ hx,legValue,h.first_pair,h.second_pair]

variable {D} {R : RingFields M} {t : M} (G : D.Diagram R t)
include G

theorem leg_linear {i : M} (hi : r i (D.index t)) : Linear h (R 0) (D.obj t i) (D.fields R t) (D.leg t i) := by
  obtain ⟨_,f,_⟩ := h.table_function D.legValue_class (h.opair t i) (D.obj t i 0)
  refine ⟨h.IsFunction_of_values f (fun x hx => (D.leg_value hx).symm ▸ D.ι_mem hi hx),?_,?_⟩
  · intro x hx y hy
    rw [D.leg_value (h.bin_mem (G.module _ hi).add_func hx hy),D.leg_value hx,D.leg_value hy]
    exact (add_ι G hi hx hy).symm
  · intro a ma x mx
    rw [D.leg_value (h.bin_mem (G.module _ hi).smul_func ma mx),D.leg_value mx]
    exact (smul_ι G hi ma mx).symm

theorem linear_iff {X : Fields M} {f : M} (ff : IsFunction r (D.colimit t) (X 0) f) : Linear h (R 0) (D.fields R t) X f ↔
    ∀ i, r i (D.index t) → Linear h (R 0) (D.obj t i) X (h.compose (D.leg t i) f) := by
  constructor
  · exact fun lf _ hi => Linear.compose h (G.module _ hi) (leg_linear G hi) lf
  · intro L
    have e {i x : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0)) :
        h.value (h.compose (D.leg t i) f) x=h.value f (D.ι t i x) :=
      (h.compose_value (leg_linear G hi).func hx).trans (congrArg (h.value f) (D.leg_value hx))
    refine ⟨ff,?_,?_⟩
    · intro u mu v mv
      obtain ⟨i,hi,x,mx,y,my,rfl,rfl⟩ := jointly G mu mv
      change h.value f (h.bin (D.add t) _ _)=_
      rw [add_ι G hi mx my,← e hi (h.bin_mem (G.module _ hi).add_func mx my),← e hi mx,← e hi my]
      exact (L i hi).map_add _ mx _ my
    · intro a ma u mu
      obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mu
      change h.value f (h.bin (D.smul R t) _ _)=_
      rw [smul_ι G hi ma mx,← e hi (h.bin_mem (G.module _ hi).smul_func ma mx),← e hi mx]
      exact (L i hi).map_smul _ ma _ mx

/-- The universal property of the colimit for each cocone f in the model. -/
theorem colimit_universal {X : Fields M} {f : M}
    (L : ∀ i, r i (D.index t) → Linear h (R 0) (D.obj t i) X (h.value f i))
    (compat : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → SubsetOf r i j → ∀ x, r x (D.obj t i 0) →
      h.value (h.value f j) (h.value (D.map t i j) x)=h.value (h.value f i) x) :
    ∃! g, Linear h (R 0) (D.fields R t) X g ∧ ∀ i, r i (D.index t) → h.compose (D.leg t i) g=h.value f i := by
  have cf {i x : M → M} (ci : h.ClassMap i) (cx : h.ClassMap x) : h.ClassMap (fun p => h.value (h.value f (i p)) (x p)) :=
    ((h.classMap_const f).apply h ci).apply h cx
  obtain ⟨g,⟨fg,eg⟩,un⟩ := unique_desc G (f:=fun i => h.value (h.value f i)) cf (fun i hi _ hx => h.value_mem (L i hi).func hx) compat
  have e (g : M) {i x : M} (hi : r i (D.index t)) (mx : r x (D.obj t i 0)) :
      h.value (h.compose (D.leg t i) g) x=h.value g (D.ι t i x) := (h.compose_value (leg_linear G hi).func mx).trans (congrArg (h.value g) (D.leg_value mx))
  have eg' (i : M) (hi : r i (D.index t)) : h.compose (D.leg t i) g=h.value f i :=
    h.function_ext (h.compose_function (leg_linear G hi).func fg) (L i hi).func (fun x hx => (e _ hi hx).trans (eg _ hi x hx))
  refine ⟨g,⟨(linear_iff G fg).2 (fun i hi => (eg' i hi).symm ▸ L i hi),eg'⟩,?_⟩
  rintro p ⟨lp,ep⟩
  exact un p ⟨lp.func,fun i hi x hx => (e _ hi hx).symm.trans (congrArg (fun a => h.value a x) (ep i hi))⟩

end
end Cotorsion.GBC.InternalModule.DirectFamily
