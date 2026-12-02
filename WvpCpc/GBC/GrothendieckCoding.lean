import WvpCpc.GBC.ComplexLocalization
import WvpCpc.Grothendieck
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

namespace Cotorsion.GBC
open CategoryTheory InternalModule
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A locally small preadditive category in the model. The hom sets, zeros, identities,
addition and composition are given by class functions on the object and arrow codes. -/
structure PreadditiveCoding (h : Model r classes) (D : Type v) [Category.{w} D] [Preadditive D] where
  object : D → M
  object_injective : Function.Injective object
  objects_admitted : Set.range object∈classes
  homSet : M → M → M
  zero : M → M → M
  ident : M → M
  add : M → M → M → M → M
  comp : M → M → M → M → M → M
  homSet_class : ∀ {x y : M → M}, h.ClassMap x → h.ClassMap y → h.ClassMap (fun p=>homSet (x p) (y p))
  zero_class : ∀ {x y : M → M}, h.ClassMap x → h.ClassMap y → h.ClassMap (fun p=>zero (x p) (y p))
  ident_class : h.ClassMap ident
  add_class : ∀ {x y f g : M → M}, h.ClassMap x → h.ClassMap y → h.ClassMap f → h.ClassMap g →
    h.ClassMap (fun p=>add (x p) (y p) (f p) (g p))
  comp_class : ∀ {x y z f g : M → M}, h.ClassMap x → h.ClassMap y → h.ClassMap z → h.ClassMap f → h.ClassMap g →
    h.ClassMap (fun p=>comp (x p) (y p) (z p) (f p) (g p))
  hom (X Y : D) : (X ⟶ Y) ≃ {a : M // r a (homSet (object X) (object Y))}
  zero_eq (X Y : D) : zero (object X) (object Y)=(hom X Y 0).1
  id_eq (X : D) : ident (object X)=(hom X X (𝟙 X)).1
  add_eq {X Y : D} (f g : X ⟶ Y) : add (object X) (object Y) (hom X Y f).1 (hom X Y g).1=(hom X Y (f+g)).1
  comp_eq {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) : comp (object X) (object Y) (object Z) (hom X Y f).1 (hom Y Z g).1=(hom X Z (f ≫ g)).1

namespace PreadditiveCoding
open CoherentEnd
variable {D : Type v} [Category.{w} D] [Preadditive D] (C : PreadditiveCoding h D)
abbrev val {X Y : D} (f : X ⟶ Y) := (C.hom X Y f).1

theorem val_injective {X Y : D} : Function.Injective (C.val (X:=X) (Y:=Y)) := (Subtype.val_injective.comp (C.hom X Y).injective)

theorem mem_hom {X Y : D} {x : M} : r x (C.homSet (C.object X) (C.object Y)) ↔ ∃ f : X ⟶ Y, x=C.val f :=
  ⟨fun mx=>⟨(C.hom X Y).symm ⟨x,mx⟩,congrArg Subtype.val ((C.hom X Y).apply_symm_apply ⟨x,mx⟩).symm⟩,fun ⟨f,e⟩=>e ▸ (C.hom X Y f).2⟩

def addTable (x y : M) := operation (C.homSet x y) (C.homSet x y) (C.add_class
  (h.classMap_const x) (h.classMap_const y) h.classMap_first h.classMap_second)

theorem add_value {X Y : D} (f g : X ⟶ Y) :
    h.bin (C.addTable (C.object X) (C.object Y)) (C.val f) (C.val g)=C.val (f+g) := by
  apply (operation_value _ (C.hom X Y f).2 (C.hom X Y g).2).trans
  simpa only [h.first_pair,h.second_pair] using C.add_eq f g

def compTable (x y z : M) := operation (C.homSet x y) (C.homSet y z) (C.comp_class
  (h.classMap_const x) (h.classMap_const y) (h.classMap_const z) h.classMap_first h.classMap_second)

theorem comp_value {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    h.bin (C.compTable (C.object X) (C.object Y) (C.object Z)) (C.val f) (C.val g)=C.val (f ≫ g) := by
  apply (operation_value _ (C.hom X Y f).2 (C.hom Y Z g).2).trans
  simpa only [h.first_pair,h.second_pair] using C.comp_eq f g

def endMul (u : M) := operation (C.homSet u u) (C.homSet u u) (C.comp_class
  (h.classMap_const u) (h.classMap_const u) (h.classMap_const u) h.classMap_second h.classMap_first)

theorem mul_value {U : D} (f g : End U) : h.bin (C.endMul (C.object U)) (C.val f) (C.val g)=C.val (f*g) := by
  apply (operation_value _ (C.hom U U f).2 (C.hom U U g).2).trans
  simpa only [h.first_pair,h.second_pair] using C.comp_eq g f

def endRing (U : D) : RingFields M :=
  let u := C.object U
  ![C.homSet u u,C.zero u u,C.ident u,C.addTable u u,C.endMul u]

def homModule (u x : M) : Fields M := ![C.homSet u x,C.zero u x,C.addTable u x,C.compTable u u x]

def scalar (U : D) : Complex.ScalarPresentation h (C.endRing U) (End U) where
  val := C.val
  members _ := C.mem_hom
  zero := C.zero_eq _ _
  one := C.id_eq _
  add := C.add_value
  mul := C.mul_value

def homPresentation (U X : D) : Complex.PointPresentation (C.scalar U) (C.homModule (C.object U) (C.object X)) (U ⟶ X) where
  val := C.val
  inj := C.val_injective
  members _ := C.mem_hom
  zero := C.zero_eq _ _
  add := C.add_value
  smul := C.comp_value

end PreadditiveCoding
end
end Cotorsion.GBC
