import WvpCpc.Transfer.Adjunction
import WvpCpc.Transfer.Degreewise
import WvpCpc.Transfer.CotorsionPair
import WvpCpc.Transfer.ComplexExtension

namespace Cotorsion.Transfer

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped ZeroObject
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]

instance : (cokernelFunctor C).IsLeftAdjoint := (cokernelAdjunction C).isLeftAdjoint

theorem extension_shortExact (K : ShortComplex C) {Z : C} (h : K.X₃ ⟶ Z)
    (w : K.g ≫ h = 0) : (extension K h w).ShortExact :=
  (shortExact_iff_degreewise _).2 (degreewise_shortExact K h w)

/-- A morphism of complexes that is epic in degree one and monic in degree two gives a monomorphism
on the cokernels of the last differentials. -/
theorem mono_cokernel_map {K P : ShortComplex C} (j : K ⟶ P) [Epi j.τ₂] [Mono j.τ₃] :
    Mono ((cokernelFunctor C).map j) := by
  let a := pushout.inl j.τ₃ (cokernel.π K.g)
  let b := pushout.inr j.τ₃ (cokernel.π K.g)
  have hw : P.g ≫ a = 0 := by
    apply (cancel_epi j.τ₂).mp
    rw [← assoc, j.comm₂₃, assoc]
    change K.g ≫ j.τ₃ ≫ pushout.inl _ _ = _
    rw [pushout.condition, cokernel.condition_assoc, comp_zero, zero_comp]
  let d := cokernel.desc P.g a hw
  haveI : Mono b := inferInstanceAs (Mono (pushout.inr j.τ₃ (cokernel.π K.g)))
  apply mono_of_mono_fac (g := d) (h := b)
  apply (cancel_epi (cokernel.π K.g)).mp
  simp [cokernelFunctor, d, a, b, pushout.condition]

/-- The short exact sequence ending in the complex concentrated in degree two
remains short exact after taking the cokernel of the last differential. -/
theorem cokernel_shortExact {K P : ShortComplex C} {Y : C}
    (j : K ⟶ P) (p : P ⟶ (lastDegree C).obj Y) (w : j ≫ p = 0)
    (he : (ShortComplex.mk j p w).ShortExact) :
    ((ShortComplex.mk j p w).map (cokernelFunctor C)).ShortExact := by
  let S := ShortComplex.mk j p w
  obtain ⟨_, h₂, h₃⟩ := (shortExact_iff_degreewise S).mp he
  haveI : IsIso j.τ₂ := h₂.isIso_f_iff.mpr (isZero_zero _)
  haveI : Mono j.τ₃ := h₃.mono_f
  haveI := he.epi_g
  haveI : Epi p := he.epi_g
  exact ShortComplex.ShortExact.mk'
    (he.exact.map_of_epi_of_preservesCokernel _ he.epi_g inferInstance)
    (mono_cokernel_map j) (inferInstanceAs (Epi ((cokernelFunctor C).map p)))

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The object `FP` is in the left class in Lemma 4.2. -/
theorem left_class {L : C ⥤ D} {Γ : D ⥤ C} (adj : L ⊣ Γ)
    {A B : D → Prop} (hAB : IsCotorsionPair A B)
    (hΓ : ∀ {B₀ Z Y : D}, B B₀ → ∀ (i : B₀ ⟶ Z) (p : Z ⟶ Y) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → Epi (Γ.map p))
    (P : ShortComplex C) (hP : ∀ Y, B Y → ExtOrth P ((Γ ⋙ lastDegree C).obj Y)) :
    A ((cokernelFunctor C ⋙ L).obj P) := by
  apply (hAB.left_iff _).mpr
  intro Y hY
  apply extOrth_of_adjunction (transferAdjunction C adj) P Y (hP Y hY)
  intro Z X i p w he
  haveI := hΓ hY i p w he
  exact Functor.map_epi (lastDegree C) (Γ.map p)

end Cotorsion.Transfer
