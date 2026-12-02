import WvpCpc.Transfer.CotorsionPair

namespace Cotorsion

open CategoryTheory CategoryTheory.Limits

universe u v r m
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An `A`-precover of `X`. -/
def IsPrecover (A : C → Prop) {P X : C} (p : P ⟶ X) : Prop :=
  A P ∧ ∀ (Y : C), A Y → ∀ f : Y ⟶ X, ∃ g : Y ⟶ P, g ≫ p = f

/-- Every special precover is a precover by the pullback argument of §2. -/
theorem isPrecover_of_shortExact {A B : C → Prop} (hAB : IsCotorsionPair A B)
    {X P K : C} (hP : A P) (hK : B K) (j : K ⟶ P) (p : P ⟶ X) (w : j ≫ p = 0)
    (h : (ShortComplex.mk j p w).ShortExact) : IsPrecover A p :=
  ⟨hP, fun Y hY f => ExtOrth.lift ((hAB.left_iff Y).mp hY K hK) j p w h f⟩

/-- Theorem 2.1, (2) ⇒ (3), for every ring and right module in the indicated universes. -/
theorem exists_precover_of_cpc (h : CPC.{r,m}) (R : Type r) [Ring R]
    (A B : ModuleCat.{m} Rᵐᵒᵖ → Prop) (hAB : IsCotorsionPair A B)
    (X : ModuleCat.{m} Rᵐᵒᵖ) : ∃ (P : ModuleCat.{m} Rᵐᵒᵖ) (p : P ⟶ X), IsPrecover A p := by
  obtain ⟨K, P, j, p, w, hK, hP, hseq⟩ := (h R A B hAB X).1
  exact ⟨P, p, isPrecover_of_shortExact hAB hP hK j p w hseq⟩

end Cotorsion
