import WvpCpc.GBC.AbelianIntegerAction

namespace Cotorsion.GBC.InternalInteger
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- The points of the integer ring of the model. -/
abbrev Element := (axioms N).toAdditive.Element

namespace Element
variable {N}
instance : One (Element N) := ⟨⟨_,(axioms N).one_mem⟩⟩
instance : Mul (Element N) := ⟨fun a b => ⟨_,h.bin_mem (axioms N).mul_func a.2 b.2⟩⟩
instance : CommRing (Element N) := CommRing.ofMinimalAxioms add_assoc zero_add neg_add_cancel
  (fun a b c => Subtype.ext ((axioms N).mul_assoc _ a.2 _ b.2 _ c.2))
  (fun a b => Subtype.ext (InternalInteger.mul_comm N a.2 b.2))
  (fun a => Subtype.ext ((axioms N).one_mul _ a.2))
  (fun a b c => Subtype.ext ((axioms N).left_distrib _ a.2 _ b.2 _ c.2))

instance : Nontrivial (Element N) := ⟨⟨0,1,fun eqn => zero_ne_one N (congrArg Subtype.val eqn)⟩⟩
end Element

/-- An internal right integer module gives an ordinary module on its points over the model's integer scalars. -/
def moduleOfPoints {X : Fields M} (A : RightModule h (fields N) X) : Module (Element N) A.toAdditive.Element where
  smul a x := ⟨_,h.bin_mem A.smul_func a.2 x.2⟩
  one_smul x := Subtype.ext (A.one_smul _ x.2)
  mul_smul a b x := Subtype.ext ((congrArg (fun d => h.bin (X 3) d x.1) (mul_comm N a.2 b.2)).trans (A.mul_smul _ a.2 _ b.2 _ x.2))
  smul_add a x y := Subtype.ext (A.smul_add _ a.2 _ x.2 _ y.2)
  smul_zero a := Subtype.ext (A.smul_zero _ a.2)
  add_smul a b x := Subtype.ext (A.add_smul _ a.2 _ b.2 _ x.2)
  zero_smul x := Subtype.ext (A.zero_smul _ x.2)

end
end Cotorsion.GBC.InternalInteger
