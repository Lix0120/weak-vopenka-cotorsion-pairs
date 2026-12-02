import WvpCpc.GBC.IntegerScalars

namespace Cotorsion.GBC.InternalModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

/-- An internal natural number object and an internal commutative coefficient ring. -/
structure Coefficients where
  naturals : NaturalNumbers h
  fields : RingFields M
  axioms : RingAxioms h fields
  comm : ∀ {a b}, r a (fields 0) → r b (fields 0) → h.bin (fields 4) a b = h.bin (fields 4) b a

namespace Coefficients
variable {h} (N : Coefficients h)
noncomputable section

def integer (W : NaturalNumbers h) : Coefficients h := ⟨W,InternalInteger.fields W,InternalInteger.axioms W,InternalInteger.mul_comm W⟩

instance : CoeTail (NaturalNumbers h) (Coefficients h) := ⟨integer⟩

abbrev carrier := N.fields 0
abbrev zero := N.fields 1
abbrev one := N.fields 2
abbrev add := N.fields 3
abbrev mul := N.fields 4
abbrev Element := N.axioms.toAdditive.Element

namespace Element
variable {N}
instance : One N.Element := ⟨⟨_,N.axioms.one_mem⟩⟩
instance : Mul N.Element := ⟨fun a b => ⟨_,h.bin_mem N.axioms.mul_func a.2 b.2⟩⟩
instance : CommRing N.Element := CommRing.ofMinimalAxioms add_assoc zero_add neg_add_cancel
  (fun a b c => Subtype.ext (N.axioms.mul_assoc _ a.2 _ b.2 _ c.2))
  (fun a b => Subtype.ext (N.comm a.2 b.2))
  (fun a => Subtype.ext (N.axioms.one_mul _ a.2))
  (fun a b c => Subtype.ext (N.axioms.left_distrib _ a.2 _ b.2 _ c.2))
end Element

def moduleOfPoints {X : Fields M} (A : RightModule h N.fields X) : Module N.Element A.toAdditive.Element where
  smul a x := ⟨_,h.bin_mem A.smul_func a.2 x.2⟩
  one_smul x := Subtype.ext (A.one_smul _ x.2)
  mul_smul a b x := Subtype.ext ((congrArg (fun d => h.bin (X 3) d x.1) (N.comm a.2 b.2)).trans (A.mul_smul _ a.2 _ b.2 _ x.2))
  smul_add a x y := Subtype.ext (A.smul_add _ a.2 _ x.2 _ y.2)
  smul_zero a := Subtype.ext (A.smul_zero _ a.2)
  add_smul a b x := Subtype.ext (A.add_smul _ a.2 _ b.2 _ x.2)
  zero_smul x := Subtype.ext (A.zero_smul _ x.2)
end
end Coefficients
end Cotorsion.GBC.InternalModule
