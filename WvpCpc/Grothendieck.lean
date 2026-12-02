import WvpCpc.Precover
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

namespace Cotorsion

open CategoryTheory CategoryTheory.Limits
universe w u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A class A is generating if every object is a quotient of an object in A. -/
def Generating (A : C → Prop) : Prop :=
  ∀ X, ∃ (P : C) (p : P ⟶ X), A P ∧ Epi p

theorem IsCotorsionPair.generating_of_enoughProjectives [EnoughProjectives C]
    {A B : C → Prop} (hAB : IsCotorsionPair A B) : Generating A := by
  intro X
  refine ⟨Projective.over X, Projective.π X, (hAB.left_iff _).mpr ?_, inferInstance⟩
  intro K _ Z j p w h
  letI : Epi p := h.epi_g
  exact Projective.factors (𝟙 _) p

/-- The regular module is a generator of its module category. -/
theorem regularModule_isSeparator (R : Type w) [Ring R] : IsSeparator (ModuleCat.of R R) := by
  intro X Y f g h
  ext x
  let i : ModuleCat.of R R ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
  have eq := congrArg (fun k : ModuleCat.of R R ⟶ Y => k.hom 1) (h _ rfl i)
  simpa [i] using eq

theorem moduleCat_isGrothendieck (R : Type w) [Ring R] :
    IsGrothendieckAbelian.{w} (ModuleCat.{w} R) where
  hasSeparator := ⟨⟨ModuleCat.of R R, regularModule_isSeparator R⟩⟩

/-- The Grothendieck-category assertion of Theorem 4.1 at universe w. -/
def GrothendieckCPC : Prop := ∀ (E : Type (w+1)) [Category.{w} E] [Abelian E]
    [IsGrothendieckAbelian.{w} E] (A B : E → Prop), IsCotorsionPair A B →
      Generating A → IsComplete A B

/-- Theorem 4.1, the implication from Grothendieck categories to module categories. -/
theorem cpc_of_grothendieckCPC (h : GrothendieckCPC.{w}) : CPC.{w,w} := by
  intro R _ A B hAB
  letI := moduleCat_isGrothendieck Rᵐᵒᵖ
  exact h (ModuleCat.{w} Rᵐᵒᵖ) A B hAB hAB.generating_of_enoughProjectives

omit [Abelian C] in
/-- Choose a generator in the generating left class. -/
theorem exists_separator_mem [HasSeparator C] {A : C → Prop} (hA : Generating A) :
    ∃ U, A U ∧ IsSeparator U := by
  obtain ⟨U,p,hU,hp⟩ := hA (separator C)
  refine ⟨U,hU,?_⟩
  intro X Y f g hfg
  apply isSeparator_separator C f g
  rintro _ rfl a
  apply (cancel_epi p).mp
  simpa only [Category.assoc] using hfg U rfl (p ≫ a)

/-- Hom(U,–) preserves epimorphisms with kernel in B when U is in A. -/
theorem epi_coyoneda_of_shortExact {A B : C → Prop} (hAB : IsCotorsionPair A B)
    {U K P X : C} (hU : A U) (hK : B K) (j : K ⟶ P) (p : P ⟶ X)
    (w : j ≫ p = 0) (h : (ShortComplex.mk j p w).ShortExact) :
    Epi ((preadditiveCoyonedaObj U).map p) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact fun a => ExtOrth.lift ((hAB.left_iff U).mp hU K hK) j p w h a

end Cotorsion
