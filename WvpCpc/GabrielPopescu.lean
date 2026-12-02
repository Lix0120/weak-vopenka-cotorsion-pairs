import WvpCpc.GabrielPopescu.GabrielPopescu
import WvpCpc.Grothendieck
import WvpCpc.Transfer

namespace Cotorsion
open CategoryTheory CategoryTheory.Limits CategoryTheory.IsGrothendieckAbelian
universe w

/-- Theorem 4.1. CPC holds if and only if every cotorsion pair with generating
left class in a Grothendieck category is complete. -/
theorem theorem_4_1 : CPC.{w,w} ↔ GrothendieckCPC.{w} := by
  refine ⟨?_, cpc_of_grothendieckCPC⟩
  intro hcpc C _ _ _ A B hAB hgen
  obtain ⟨U,hU,hsep⟩ := exists_separator_mem hgen
  letI := GabrielPopescu.full U hsep
  letI := (isSeparator_iff_faithful_preadditiveCoyonedaObj U).mp hsep
  letI := GabrielPopescu.preservesFiniteLimits U hsep
  apply lemma_4_2 hcpc (End U) (tensorObjPreadditiveCoyonedaObjAdjunction U) hAB
  intro K Z Y hK i p w he
  exact epi_coyoneda_of_shortExact hAB hU hK i p w he

end Cotorsion
