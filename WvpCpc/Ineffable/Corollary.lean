import WvpCpc.Ineffable.Reflection

namespace Cotorsion
open Ineffable Set
universe u

/-- Corollary 3.2 for an I-list, where I is the class of completely ineffable cardinals. -/
theorem corollary_3_2 (hg : GenericWeakVopenka.{u}) (θ : Ordinal.{u})
    (U : {ξ : Ordinal.{u} // I ξ} → Set Ordinal.{u}) (hU : ∀ ξ, U ξ ⊆ Iio ξ.val) :
    ∃ κ > θ, ∃ hκ : I κ, CompletelyIneffable κ
      {ξ | ξ < κ ∧ ∃ hξ : I ξ, U ⟨ξ,hξ⟩ = U ⟨κ,hκ⟩ ∩ Iio ξ} := by
  classical
  let L (ξ : Ordinal.{u}) := if h : I ξ then U ⟨ξ,h⟩ else ∅
  have hL (ξ : Ordinal.{u}) : L ξ ⊆ Iio ξ := by
    dsimp only [L]
    split_ifs with h
    · exact hU _
    · exact empty_subset _
  obtain ⟨κ,hgt,hκ,hS⟩ := reflection_of_genericWeakVopenka hg θ L hL
  refine ⟨κ,hgt,hκ,?_⟩
  convert hS using 1
  ext ξ
  by_cases hi : I ξ <;> simp [Ineffable.agreementSet,L,hκ,hi]

end Cotorsion
