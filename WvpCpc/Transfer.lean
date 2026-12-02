import WvpCpc.Transfer.Precovers
import WvpCpc.Transfer.Salce
import WvpCpc.Transfer.ModuleEnvelope
import WvpCpc.Transfer.Injectives

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe r m u v

/-- Lemma 4.2. Assume CPC. Let `L : Mod-R ⥤ D` be exact with right adjoint `Γ`
and invertible counit. If `Γ` preserves epimorphisms with kernel in `B`, then
the cotorsion pair `(A,B)` is complete. -/
theorem lemma_4_2 (hcpc : CPC.{r,m}) (R : Type r) [Ring R]
    {D : Type u} [Category.{v} D] [Abelian D]
    {L : ModuleCat.{m} Rᵐᵒᵖ ⥤ D} {Γ : D ⥤ ModuleCat.{m} Rᵐᵒᵖ}
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)] {A B : D → Prop}
    (hAB : IsCotorsionPair A B)
    (hΓ : ∀ {B₀ Z Y : D}, B B₀ → ∀ (i : B₀ ⟶ Z) (p : Z ⟶ Y) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → Epi (Γ.map p)) : IsComplete A B := by
  letI := adj.isLeftAdjoint
  letI := ModuleEnvelope.enoughInjectives_of_cpc hcpc R
  letI := enoughInjectives_of_localization adj (fun X => ModuleEnvelope.exists_envelope X)
  exact complete_of_precovers hAB (precover_of_cpc R hcpc adj hAB hΓ)

end Cotorsion
