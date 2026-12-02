import WvpCpc.GBC.MaterialEvaluation
import WvpCpc.GBC.CountableGraphCategory
import WvpCpc.GBC.FreeCoefficients

namespace Cotorsion.GBC.BoundedGraph
open InternalModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {I : M}

structure ModuleFunctor (h : Model r classes) (R : RingFields M) (I : M) where
  obj : M → Fields M
  arrow : M → M
  obj_class : ∀ i, h.ClassMap (fun X => obj X i)
  arrow_class : h.ClassMap arrow
  module : ∀ X, r X (objects h I) → RightModule h R (obj X)
  linear : ∀ X Y f, r X (objects h I) → r Y (objects h I) → IsGraphHom r X Y f →
    Linear h (R 0) (obj X) (obj Y) (arrow (tag h X Y f))
  identity : ∀ X, r X (objects h I) → arrow (identity h X)=h.identity (obj X 0)
  comp : ∀ X Y Z f g, r X (objects h I) → r Y (objects h I) → r Z (objects h I) →
    IsGraphHom r X Y f → IsGraphHom r Y Z g →
    h.compose (arrow (tag h X Y f)) (arrow (tag h Y Z g))=arrow (tag h X Z (h.compose f g))

namespace ModuleFunctor
variable (B : ModuleFunctor h R I)
noncomputable section

abbrev map (X Y f : M) := B.arrow (tag h X Y f)

def PreservesInjections := ∀ X Y f, r X (objects h I) → r Y (objects h I) → IsGraphHom r X Y f →
  Injection h (h.first X) (h.first Y) f → Injection h (B.obj X 0) (B.obj Y 0) (B.map X Y f)

/-- Przeździecki's Lemma 3.9 at an element of the group of X. -/
def LiftsAt := ∀ X, r X (objects h I) → ∃ t, r t (B.obj X 0) ∧
  ∀ U V k, r U (objects h I) → r V (objects h I) → IsGraphHom r U V k → Injection h (h.first U) (h.first V) k →
  ∀ f, Linear h (R 0) (B.obj X) (B.obj V) f → (∃ y, r y (B.obj U 0) ∧ h.value (B.map U V k) y=h.value f t) →
  ∃ l, Linear h (R 0) (B.obj X) (B.obj U) l ∧ h.compose l (B.map U V k)=f

def AlmostFull (N : NaturalNumbers h) := ∀ X Y, r X (objects h I) → r Y (objects h I) →
  let A := homs (h:=h) (R 0) (B.obj X) (B.obj Y)
  let V := FreeModule.carrier N R (graphHoms h X Y)
  ∃ e, Injection h A V e ∧ Surjection h A V e ∧
    (∀ f, r f A → ∀ g, r g A → ∀ t, r t A →
      (∀ x, r x (B.obj X 0) → h.value t x=h.bin (B.obj Y 2) (h.value f x) (h.value g x)) →
      ∀ k, IsGraphHom r X Y k → h.bin e t k=h.bin (R 3) (h.bin e f k) (h.bin e g k)) ∧
    ∀ f, IsGraphHom r X Y f → ∀ g, IsGraphHom r X Y g →
      (f=g → h.bin e (B.map X Y f) g=R 2) ∧ (f≠g → h.bin e (B.map X Y f) g=R 1)

theorem map_class {X Y f : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) :
    h.ClassMap (fun t => B.map (X t) (Y t) (f t)) := (cx.pair h (cy.pair h cf)).comp h B.arrow_class

end
end ModuleFunctor
end Cotorsion.GBC.BoundedGraph
