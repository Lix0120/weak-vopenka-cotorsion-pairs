import WvpCpc.GBC.GraphDirectSystem
import WvpCpc.GBC.SurjectiveMaps
import WvpCpc.GBC.FiniteCardinality

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {I S : M}
noncomputable section

theorem image_small_of_hom {X Y f U : M} (gf : IsGraphHom r X Y f) (hu : r U (smallSubsets h X I)) :
    r (h.image f U) (smallSubsets h Y I) := by
  obtain ⟨uv,g,ig⟩ := (mem_smallSubsets h).1 hu
  have sur : Surjection h U (h.image f U) (h.restrict f U) := by
    refine ⟨h.restrict_function (fun x hx => h.mem_image.2 ⟨x,hx,rfl⟩),?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := h.mem_image.1 hy
    exact ⟨x,hx,h.restrict_value _ hx⟩
  obtain ⟨_,back,_⟩ := sur.section_injection
  refine (mem_smallSubsets h).2 ⟨?_,_,back.then_inj ig⟩
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := h.mem_image.1 hy
  exact h.value_mem (gf.values (h:=h)).1 (uv x hx)

theorem image_subset_of_subset (f : M) {U V : M} (uv : SubsetOf r U V) : SubsetOf r (h.image f U) (h.image f V) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.mem_image.1 hy
  exact h.mem_image.2 ⟨x,uv x hx,rfl⟩

theorem image_identity {X U : M} (uv : SubsetOf r U X) : h.image (h.identity X) U=U := by
  apply h.extensional
  intro z
  constructor
  · intro mz
    obtain ⟨x,hx,rfl⟩ := h.mem_image.1 mz
    exact (h.identity_value (uv x hx)).symm ▸ hx
  · intro mz
    exact h.mem_image.2 ⟨z,mz,h.identity_value (uv _ mz)⟩

theorem image_comp {X Y f g U : M} (ff : IsFunction r X Y f) (uv : SubsetOf r U X) :
    h.image (h.compose f g) U=h.image g (h.image f U) := by
  apply h.extensional
  intro z
  constructor
  · intro mz
    obtain ⟨x,hx,rfl⟩ := h.mem_image.1 mz
    exact h.mem_image.2 ⟨_,h.mem_image.2 ⟨x,hx,rfl⟩,(h.compose_value ff (uv x hx)).symm⟩
  · intro mz
    obtain ⟨y,hy,rfl⟩ := h.mem_image.1 mz
    obtain ⟨x,hx,rfl⟩ := h.mem_image.1 hy
    exact h.mem_image.2 ⟨x,hx,h.compose_value ff (uv x hx)⟩

namespace GlobalCharts
variable (C : GlobalCharts (h:=h) I S)

def arrow (X Y f U V : M) := h.compose (h.compose ((C.chart X).inc U) f) ((C.chart Y).back V)

theorem arrow_class {X Y f U V : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) (cu : h.ClassMap U) (cv : h.ClassMap V) :
    h.ClassMap (fun p => C.arrow (X p) (Y p) (f p) (U p) (V p)) := h.classMap_compose (h.classMap_compose (C.inc_class cx cu) cf) (C.back_class cy cv)

variable (sub : SubsetOf r S (objects h I)) {X Y f U V : M}
variable (gx : IsGraph r X) (gy : IsGraph r Y) (gf : IsGraphHom r X Y f)
variable (hu : r U (smallSubsets h X I)) (hv : r V (smallSubsets h Y I)) (inside : SubsetOf r (h.image f U) V)

include sub gx gy gf hu hv inside in
theorem arrow_hom : IsGraphHom r ((C.chart X).rep U) ((C.chart Y).rep V) (C.arrow X Y f U V) := by
  let A := C.chart X
  let B := C.chart Y
  let a := h.compose (A.inc U) f
  have hi := ((mem_graphInjections h).1 (A.inc_inj sub gx hu)).1
  have fg := IsGraphHom.comp (h:=h) (A.rep_graph sub hu) gy hi gf
  have mem (x : M) (mx : r x (h.first (A.rep U))) : r (h.value a x) V := by
    rw [show h.value a x=_ from h.compose_value (g:=f) (hi.values (h:=h)).1 mx]
    exact inside _ (h.mem_image.2 ⟨_,h.value_mem (A.chart _ hu).forward_func mx,rfl⟩)
  have fa : IsFunction r (h.first (A.rep U)) (h.first (inducedGraph h Y V)) a := by
    simpa only [induced_vertices] using h.IsFunction_of_values (fg.values (h:=h)).1 mem
  have aa := IsGraphHom.of_values (h:=h) (A.rep_graph sub hu) (induced_graph h Y V) fa (fun x y edge mx my =>
    (induced_edge h).2 ⟨(fg.values (h:=h)).2 _ _ edge mx my,mem x mx,mem y my⟩)
  exact IsGraphHom.comp (A.rep_graph sub hu) (B.rep_graph sub hv) aa (B.chart V hv).back

include sub gx gf hu hv inside in
theorem arrow_value {x : M} (mx : r x (h.first ((C.chart X).rep U))) :
    h.value ((C.chart Y).inc V) (h.value (C.arrow X Y f U V) x) = h.value f (h.value ((C.chart X).inc U) x) := by
  let A := C.chart X
  let B := C.chart Y
  have hi := ((mem_graphInjections h).1 (A.inc_inj sub gx hu)).2.func
  have ff := (gf.values (h:=h)).1
  have fa := h.compose_function hi ff
  have mem : r (h.value f (h.value (A.inc U) x)) V :=
    inside _ (h.mem_image.2 ⟨_,h.value_mem (A.chart _ hu).forward_func mx,rfl⟩)
  rw [arrow,h.compose_value fa mx,h.compose_value hi mx]
  exact (B.chart V hv).right_value mem

include sub gx gy gf hu hv inside in
theorem arrow_injective (inj : Injection h (h.first X) (h.first Y) f) :
    Injection h (h.first ((C.chart X).rep U)) (h.first ((C.chart Y).rep V)) (C.arrow X Y f U V) := by
  refine ⟨((C.arrow_hom sub gx gy gf hu hv inside).values (h:=h)).1,?_⟩
  intro x mx y my e
  have ci := (mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hu)
  have eq := (C.arrow_value sub gx gf hu hv inside mx).symm.trans ((congrArg (h.value ((C.chart Y).inc V)) e).trans (C.arrow_value sub gx gf hu hv inside my))
  exact ci.2.inj x mx y my (inj.inj _ (h.value_mem ci.2.func mx) _ (h.value_mem ci.2.func my) eq)

end GlobalCharts
end
end Cotorsion.GBC.BoundedGraph
