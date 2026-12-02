import WvpCpc.GBC.Coefficients
import WvpCpc.GBC.TwoElementRing

namespace Cotorsion.GBC.TwoElementRing
open InternalModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- Coefficients over the internal field of two elements. -/
noncomputable def coefficients (N : NaturalNumbers h) : Coefficients h where
  naturals := N
  fields := fields h
  axioms := axioms h
  comm := mul_comm h

end Cotorsion.GBC.TwoElementRing
