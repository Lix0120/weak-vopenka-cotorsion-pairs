import WvpCpc.Generic.Orthogonal
import WvpCpc.Generic.Sections
import WvpCpc.Ineffable.Corollary

namespace Cotorsion
open Cardinal OneRing
universe u

/-- Theorem 3.1 for every set-sized finitary relational language. -/
theorem theorem_3_1 (hcpc : CPC.{u,u}) : GenericWeakVopenka.{u} := by
  intro S arity
  constructor
  intro bad
  obtain ⟨T⟩ := bad.tower ℵ₁
  letI : Fact ((ℵ₀ : Cardinal.{u}) ≤ ℵ₁) := ⟨aleph0_lt_aleph_one.le⟩
  apply T.not_cpc aleph0_lt_aleph_one.le _ _ hcpc
  · exact fun i j => T.orthogonal_of_coordinates i j (T.section_of_coordinates i j)
  · intro i
    apply T.hom_zero_of_sections i i
    exact (T.basis i i).linear_sections_zero (upper_nat aleph0_lt_aleph_one.le) (T.noPoint i i)

/-- The CPC consequence of Theorem 3.1 and Corollary 3.2. -/
theorem corollary_3_2_of_cpc (hcpc : CPC.{u,u}) (θ : Ordinal.{u})
    (U : {ξ : Ordinal.{u} // Ineffable.I ξ} → Set Ordinal.{u}) (hU : ∀ ξ, U ξ ⊆ Set.Iio ξ.val) :
    ∃ κ > θ, ∃ hκ : Ineffable.I κ, Ineffable.CompletelyIneffable κ
      {ξ | ξ < κ ∧ ∃ hξ : Ineffable.I ξ, U ⟨ξ,hξ⟩ = U ⟨κ,hκ⟩ ∩ Set.Iio ξ} :=
  corollary_3_2 (theorem_3_1 hcpc) θ U hU

end Cotorsion
