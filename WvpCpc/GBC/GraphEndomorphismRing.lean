import WvpCpc.GBC.AdicEndomorphismRing

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- The category ring of the graphs on subsets of the internal natural numbers is
the endomorphism ring of an abelian group in the model. -/
theorem category_endomorphismRing :
    let S := monoidWithZero (h:=h) N.set
    let C := categoryAlgebra (Coefficients.integer N) N.set
    ∃ θ w, ∃ D : CornerData N S.basis θ w, D.B=C.B ∧
      Nonempty (D.EndomorphismRing (ContractedMonoidRing.Algebra.unit (N:=Coefficients.integer N) (S:=S))) := by
  let S := monoidWithZero (h:=h) N.set
  let C := categoryAlgebra (Coefficients.integer N) N.set
  let one := ContractedMonoidRing.Algebra.unit (N:=Coefficients.integer N) (S:=S)
  obtain ⟨θ,w,D,d⟩ := CornerData.exists_data C.B (categoryRing_le_continuum N)
  refine ⟨θ,w,D,d,D.exists_endomorphismRing one ?_ ?_ ?_⟩
  · intro x; rw [d]; exact C.one_mul x
  · intro x; rw [d]; exact C.mul_one x
  · intro x y z; rw [d]; exact C.assoc x y z

end
end Cotorsion.GBC.BoundedGraph
