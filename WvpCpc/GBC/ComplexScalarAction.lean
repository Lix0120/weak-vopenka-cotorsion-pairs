import WvpCpc.GBC.ComplexRepresentation

namespace Cotorsion.GBC.InternalModule.Complex.ScalarPresentation
open MulOpposite
universe u v
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable {S : Type v} [Ring S] (P : ScalarPresentation h R S) {X : Fields M} (B : RightModule h R X)
theorem mem (s : S) : r (P.val s) (R 0) := (P.members _).2 ⟨s,rfl⟩
def action : Module Sᵐᵒᵖ B.toAdditive.Element where
  smul s x := ⟨_,h.bin_mem B.smul_func (P.mem s.unop) x.2⟩
  one_smul x := Subtype.ext ((congrArg (fun a=>h.bin (X 3) a x.1) P.one.symm).trans (B.one_smul _ x.2))
  mul_smul s t x := Subtype.ext ((congrArg (fun a=>h.bin (X 3) a x.1) (P.mul t.unop s.unop).symm).trans (B.mul_smul _ (P.mem s.unop) _ (P.mem t.unop) _ x.2))
  smul_add s x y := Subtype.ext (B.smul_add _ (P.mem s.unop) _ x.2 _ y.2)
  smul_zero s := Subtype.ext (B.smul_zero _ (P.mem s.unop))
  add_smul s t x := Subtype.ext ((congrArg (fun a=>h.bin (X 3) a x.1) (P.add s.unop t.unop).symm).trans (B.add_smul _ (P.mem s.unop) _ (P.mem t.unop) _ x.2))
  zero_smul x := Subtype.ext ((congrArg (fun a=>h.bin (X 3) a x.1) P.zero.symm).trans (B.zero_smul _ x.2))

def bundle : ModuleCat.{u} Sᵐᵒᵖ := by
  letI := P.action B
  exact ModuleCat.of _ B.toAdditive.Element

def pointPresentation : PointPresentation P X (P.bundle B) where
  val := Subtype.val
  inj := Subtype.val_injective
  members x := ⟨fun mx => ⟨⟨x,mx⟩,rfl⟩,fun ⟨y,e⟩ => e ▸ y.2⟩
  zero := rfl
  add _ _ := rfl
  smul _ _ := rfl

end
end Cotorsion.GBC.InternalModule.Complex.ScalarPresentation
