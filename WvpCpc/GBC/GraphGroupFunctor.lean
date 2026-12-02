import WvpCpc.GBC.GraphEndomorphismRing
import WvpCpc.GBC.CountableModuleFunctor
import WvpCpc.GBC.CategoryRingCorners
import WvpCpc.GBC.SubmoduleRestriction

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

abbrev integerRing := InternalInteger.fields N
abbrev graphAlgebra := categoryAlgebra (Coefficients.integer N) N.set
abbrev algebraUnit := ContractedMonoidRing.Algebra.unit (N:=Coefficients.integer N) (S:=monoidWithZero (h:=h) N.set)

structure GroupRepresentation where
  θ : M
  w : M
  D : CornerData N (Basis.basis h N.set) θ w
  product : D.B=(graphAlgebra N).B
  ring : D.EndomorphismRing (algebraUnit N)

namespace GroupRepresentation
variable {N} (P : GroupRepresentation N)
theorem exists_representation (N : NaturalNumbers h) : Nonempty (GroupRepresentation N) := by
  obtain ⟨θ,w,D,m,R⟩ := category_endomorphismRing N
  exact ⟨θ,w,D,m,R.some⟩

def element (t : M) := ContractedMonoidRing.elem (Coefficients.integer N) (monoidWithZero (h:=h) N.set) (Basis.ofArrow h t)

theorem element_class : h.ClassMap (element (N:=N)) :=
  (Basis.ofArrow_class h).comp h (ContractedMonoidRing.elem_class _ _)

def endo (t : M) := h.value P.ring.action (element (N:=N) t)

theorem endo_class : h.ClassMap P.endo := (h.classMap_const _).apply h element_class

theorem endo_linear {t : M} (ht : r t (arrows h N.set)) : P.D.End (P.endo t) :=
  mem_homs.1 (h.value_mem P.ring.injective.func (generator (Coefficients.integer N) N.set t ht).2)

theorem endo_comp {t s : M} (ht : r t (arrows h N.set)) (hs : r s (arrows h N.set)) (join : target h t=source h s) :
    P.endo (comp h t s)=h.compose (P.endo t) (P.endo s) := by
  let x := generator (Coefficients.integer N) N.set t ht
  let y := generator (Coefficients.integer N) N.set s hs
  have e := P.ring.mul y x
  rw [P.product] at e
  exact (congrArg (fun z : Corner.V (Coefficients.integer N) N.set => h.value P.ring.action z.1) (generator_mul (Coefficients.integer N) _ ht hs join)).symm.trans e

def space (X : M) := h.image (P.endo (identity h X)) P.D.group
theorem space_class : h.ClassMap P.space := h.classMap_image ((identity_class h).comp h P.endo_class) (h.classMap_const _)

def obj (X : M) := submodule h (integerRing N) P.D.moduleFields (P.space X)

theorem space_closed {X : M} (hx : r X (objects h N.set)) : InternalModule.Closed (h:=h) (P.space X) (integerRing N) P.D.moduleFields :=
  (closed_whole P.D.module).image P.D.module P.D.module (P.endo_linear (identity_mem h hx))

theorem obj_module {X : M} (hx : r X (objects h N.set)) : RightModule h (integerRing N) (P.obj X) :=
  (P.space_closed hx).module (InternalInteger.axioms N) P.D.module

theorem eval_comp {t s z : M} (ht : r t (arrows h N.set)) (hs : r s (arrows h N.set)) (join : target h t=source h s)
    (hz : r z P.D.group) : h.value (P.endo (comp h t s)) z=h.value (P.endo s) (h.value (P.endo t) z) :=
  (congrArg (h.value · z) (P.endo_comp ht hs join)).trans (h.compose_value (P.endo_linear ht).func hz)

theorem fixes {X z : M} (hx : r X (objects h N.set)) (hz : r z (P.space X)) :
    h.value (P.endo (identity h X)) z=z := by
  obtain ⟨y,hy,rfl⟩ := h.mem_image.1 hz
  have id := identity_mem h hx
  have z := (P.eval_comp id id (by simp [identity]) hy).symm
  exact z.trans (congrArg (fun t=> h.value (P.endo t) y) (by simpa only [identity,source_tag] using id_comp h id))

theorem sends {t z : M} (ht : r t (arrows h N.set)) (hz : r z P.D.group) :
    r (h.value (P.endo t) z) (P.space (target h t)) := by
  have hy : r (target h t) (objects h N.set) := by
    obtain ⟨X,_,Y,hy,f,_,rfl⟩ := (mem_arrows h).1 ht; simpa only [target_tag] using hy
  refine h.mem_image.2 ⟨_,h.value_mem (P.endo_linear ht).func hz,?_⟩
  exact (P.eval_comp ht (identity_mem h hy) (by simp [identity]) hz).symm.trans (congrArg (fun t=>h.value (P.endo t) z) (comp_id h ht))

def mapCode (t : M) := h.restrict (P.endo t) (P.space (source h t))

theorem mapCode_val {X Y f z : M} (hz : r z (P.space X)) :
    h.value (P.mapCode (tag h X Y f)) z=h.value (P.endo (tag h X Y f)) z := by
  simp only [mapCode,source_tag,h.restrict_value _ hz]

theorem map_linear {X Y f : M} (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (hf : IsGraphHom r X Y f) :
    Linear h (integerRing N 0) (P.obj X) (P.obj Y) (P.mapCode (tag h X Y f)) := by
  have ht := (tag_mem h).2 ⟨hx,hy,hf⟩
  simp only [mapCode,source_tag]
  exact (P.space_closed hx).restrictMap (P.endo_linear ht) (fun x xm=>by simpa only [target_tag] using P.sends ht ((P.space_closed hx).subset x xm))

def functor : ModuleFunctor h (integerRing N) N.set where
  obj := P.obj
  arrow := P.mapCode
  obj_class := fun k=>submodule_fields_class P.D.moduleFields P.space_class k
  arrow_class := h.classMap_restrict P.endo_class (h.classMap_first.comp h P.space_class)
  module _ := P.obj_module
  linear _ _ _ := P.map_linear
  identity X hx := by
    have H := P.map_linear hx hx (IsGraphHom.id (h:=h) _ ((mem_objects h).1 hx).2)
    apply h.function_ext H.func (h.identity_function (P.space X))
    intro x hx'
    exact (P.mapCode_val hx').trans ((P.fixes hx hx').trans (h.identity_value hx').symm)
  comp X Y Z f g hx hy hz hf hg := by
    let t := tag h X Y f
    let s := tag h Y Z g
    have ft := P.map_linear hx hy hf
    have fg := P.map_linear hy hz hg
    have fk := P.map_linear hx hz (IsGraphHom.comp (h:=h) ((mem_objects h).1 hx).2 ((mem_objects h).1 hz).2 hf hg)
    apply h.function_ext (h.compose_function ft.func fg.func) fk.func
    intro x xm
    have y : r (h.value (P.mapCode t) x) (P.space Y) := h.value_mem ft.func xm
    have eq := P.eval_comp ((tag_mem h).2 ⟨hx,hy,hf⟩) ((tag_mem h).2 ⟨hy,hz,hg⟩) (by simp) ((P.space_closed hx).subset x xm)
    have cg : comp h t s=tag h X Z (h.compose f g) := by simp [comp,t,s]
    rw [show comp h (tag h X Y f) (tag h Y Z g)=tag h X Z (h.compose f g) from cg] at eq
    exact (h.compose_value ft.func xm).trans ((P.mapCode_val y).trans ((congrArg (h.value (P.endo s)) (P.mapCode_val xm)).trans (eq.symm.trans (P.mapCode_val xm).symm)))

end GroupRepresentation
end
end Cotorsion.GBC.BoundedGraph
