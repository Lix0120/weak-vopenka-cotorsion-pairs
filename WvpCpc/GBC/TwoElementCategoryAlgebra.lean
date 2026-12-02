import WvpCpc.GBC.TwoElementCoefficients
import WvpCpc.GBC.InjectiveGraphCategory
import WvpCpc.GBC.PointedModuleMaps
import WvpCpc.GBC.PointedModuleFamily

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- The category algebra over the field of two elements on the injective graph morphisms of the skeleton S. -/
def twoElementAlgebra (I S : M) := ContractedMonoidRing.algebra (TwoElementRing.coefficients N) (injectiveMonoid h I S)

theorem twoElementAlgebra_ring (I S : M) : RingAxioms h (twoElementAlgebra N I S).fields := (twoElementAlgebra N I S).ring

def injectiveGenerator {I S : M} (f : M) (hf : r f (injectiveArrows h I S)) : ContractedMonoidRing.V (TwoElementRing.coefficients N) (injectiveMonoid h I S) :=
  ContractedMonoidRing.vector (TwoElementRing.coefficients N) (injectiveMonoid h I S) (Basis.ofArrow h f)
    ((mem_injectiveCarrier h).2 (Or.inr ((mem_injectiveBasis h).2 (Or.inr ⟨f,hf,rfl⟩))))

theorem injectiveGenerator_mul {I S f g : M} (hf : r f (injectiveArrows h I S)) (hg : r g (injectiveArrows h I S)) (e : target h f = source h g) :
    (twoElementAlgebra N I S).B.op (injectiveGenerator N g hg) (injectiveGenerator N f hf) =
    injectiveGenerator N (comp h f g) (injectiveArrows_comp h hf hg e) := by
  unfold injectiveGenerator
  rw [ContractedMonoidRing.Algebra.on_monoid]
  apply Subtype.ext
  exact congrArg (ContractedMonoidRing.elem (TwoElementRing.coefficients N) (injectiveMonoid h I S)) ((Basis.mul_arrows h f g).trans (if_pos e))

theorem injectiveGenerator_mul_zero {I S f g : M} (hf : r f (injectiveArrows h I S)) (hg : r g (injectiveArrows h I S)) (e : target h f ≠ source h g) :
    (twoElementAlgebra N I S).B.op (injectiveGenerator N g hg) (injectiveGenerator N f hf) = 0 := by
  unfold injectiveGenerator
  rw [ContractedMonoidRing.Algebra.on_monoid]
  apply Subtype.ext
  exact (congrArg (ContractedMonoidRing.elem (TwoElementRing.coefficients N) (injectiveMonoid h I S)) ((Basis.mul_arrows h f g).trans (if_neg e))).trans (if_pos rfl)

/-- The free coefficient group of a pointed action is a right module over the internal F₂ category algebra. -/
theorem twoElementAlgebra_module {I S : M} (P : PointedRightAction (injectiveMonoid h I S)) :
    ∃ E : P.Extension (TwoElementRing.coefficients N), RightModule h (twoElementAlgebra N I S).fields E.fields := by
  obtain ⟨E⟩ := P.exists_extension (TwoElementRing.coefficients N)
  exact ⟨E,E.module _⟩

end
end Cotorsion.GBC.BoundedGraph
