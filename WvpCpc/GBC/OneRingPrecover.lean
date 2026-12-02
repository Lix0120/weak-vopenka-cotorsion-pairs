import WvpCpc.GBC.SubadditiveColorings
import WvpCpc.GBC.GraphExtensions
import WvpCpc.GBC.Corollary

namespace Cotorsion.GBC.BoundedGraph
open Wilson Wilson.DirectedSet InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

/-- The set [X]^{≤|κ|} in the model. -/
def subsetsLE (κ X : M) := smallSubsets h (h.opair X h.emptySet) κ

theorem mem_subsetsLE {κ X U : M} : r U (subsetsLE h κ X) ↔ SubsetOf r U X ∧ ∃ f, Injection h U κ f := by
  simp only [subsetsLE,mem_smallSubsets,h.first_pair]

theorem smallSubsets_eq (H κ : M) : smallSubsets h H κ = subsetsLE h κ (h.first H) := by
  exact h.extensional _ _ (fun _ => (mem_smallSubsets h).trans (mem_subsetsLE h).symm)

/-- The coloring hypothesis of Theorem 2.1. -/
def ColoringHypothesis (N : NaturalNumbers h) (κ : M) := ∀ X, (∀ f, ¬ Injection h X κ f) →
  let D := subsetsLE h κ X
  ¬∃ c, IsFunction r (strictPairs (h := h) D) N.set c ∧ Subadditive (h := h) D c ∧ StronglyUnbounded N D c

variable {h}

theorem ColoringHypothesis.stages {N : NaturalNumbers h} {κ H : M} (colors : ColoringHypothesis h N κ)
    (large : ∀ f, ¬ Injection h (h.first H) κ f) : BoundedSubadditive N (smallSubsets h H κ) := by
  rw [smallSubsets_eq]
  exact bounded_of_no_stronglyUnbounded N (colors _ large)

/-- For every cotorsion pair over Rκ, the module k̲ has a precover by the left class. -/
def PrecoverAssertion (N : NaturalNumbers h) (κ S : M) := ∀ C : Fin 2 → Set M, (∀ l, C l ∈ classes) →
  IsPair h C (twoElementAlgebra N κ S).fields → ∃ P p, IsPrecover h C (twoElementAlgebra N κ S).fields
    P (Presheaf.linearization N (Presheaf.terminal h) κ S).fields p

theorem precoverAssertion_of_satisfiesCPC (N : NaturalNumbers h) (κ S : M) (cpc : SatisfiesCPC r classes) : PrecoverAssertion N κ S := by
  intro C cls pair
  apply exists_precover_of_satisfiesCPC cpc cls (twoElementAlgebra_ring N κ S) pair
  exact (isModule_iff_rightModule h C _ _).2 (Presheaf.rightModule N _ κ S)

end
end Cotorsion.GBC.BoundedGraph
