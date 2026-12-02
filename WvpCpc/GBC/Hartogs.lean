import WvpCpc.GBC.CardinalBounds
import WvpCpc.GBC.TwoPointFibers

namespace Cotorsion.GBC.Wilson.ModelOps
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

/-- The least ordinal with no injection into X. -/
theorem hartogs_exists (h : Model r classes) (X : M) :
    ∃ a, OrdinalIn r a ∧ ¬CardLE h a X ∧ ∀ i, r i a → CardLE h i X := by
  classical
  obtain ⟨θ,_,ot,onto⟩ := enumeration_exists h (h.powerSet X)
  obtain ⟨_,back,_⟩ := onto.section_injection
  have big : ¬CardLE h θ X := fun ⟨_,j⟩ => not_injection_power_self h X _ (back.then_inj j)
  have c := h.class_neg (CardLE.definable h.classMap_id (h.classMap_const X))
  obtain ⟨a,oa,unc,min⟩ := h.first_ordinal c ⟨θ,ot,big⟩
  exact ⟨a,oa,unc,fun i mi => by_contra (fun no => min i mi no)⟩

end Cotorsion.GBC.Wilson.ModelOps
