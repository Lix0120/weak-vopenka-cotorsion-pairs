import WvpCpc.GBC.ComplexObjects
import WvpCpc.GBC.TriangularRing
import WvpCpc.Triangular.Complex

namespace Cotorsion.GBC.InternalModule.Complex
open MulOpposite CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} (A : RingAxioms h R) {X Y : Fields M}

def moduleOfPoints (B : RightModule h R X) : Module A.Elementsᵐᵒᵖ B.toAdditive.Element where
  smul a x := ⟨_,h.bin_mem B.smul_func a.unop.2 x.2⟩
  one_smul x := Subtype.ext (B.one_smul _ x.2)
  mul_smul a b x := Subtype.ext (B.mul_smul _ a.unop.2 _ b.unop.2 _ x.2)
  smul_add a x y := Subtype.ext (B.smul_add _ a.unop.2 _ x.2 _ y.2)
  smul_zero a := Subtype.ext (B.smul_zero _ a.unop.2)
  add_smul a b x := Subtype.ext (B.add_smul _ a.unop.2 _ b.unop.2 _ x.2)
  zero_smul x := Subtype.ext (B.zero_smul _ x.2)

def pointModule (B : RightModule h R X) : ModuleCat.{u} A.Elementsᵐᵒᵖ := by
  letI := moduleOfPoints A B
  exact ModuleCat.of _ B.toAdditive.Element

def pointMap (B : RightModule h R X) (C : RightModule h R Y) {f : M} (F : Linear h (R 0) X Y f) :
    pointModule A B ⟶ pointModule A C := by
  letI := moduleOfPoints A B
  letI := moduleOfPoints A C
  exact ModuleCat.ofHom {
    toFun := fun x => ⟨_,h.value_mem F.func x.2⟩
    map_add' := fun x y => Subtype.ext (F.map_add _ x.2 _ y.2)
    map_smul' := fun s x => Subtype.ext (F.map_smul _ s.unop.2 _ x.2) }

def points (K : Complex h R) : ShortComplex (ModuleCat A.Elementsᵐᵒᵖ) :=
  ShortComplex.mk (pointMap A K.m₁ K.m₂ K.lf) (pointMap A K.m₂ K.m₃ K.lg)
    (ModuleCat.hom_ext (LinearMap.ext (fun x=>Subtype.ext (K.zero x.1 x.2))))

def pointsMap {K L : Complex h R} (F : Hom K L) : points A K ⟶ points A L :=
  ShortComplex.homMk (pointMap A K.m₁ L.m₁ (F.linear 0)) (pointMap A K.m₂ L.m₂ (F.linear 1))
    (pointMap A K.m₃ L.m₃ (F.linear 2)) (ModuleCat.hom_ext (LinearMap.ext (fun x=>Subtype.ext (F.comm₁₂ x.1 x.2))))
    (ModuleCat.hom_ext (LinearMap.ext (fun x=>Subtype.ext (F.comm₂₃ x.1 x.2))))

end
end Cotorsion.GBC.InternalModule.Complex
