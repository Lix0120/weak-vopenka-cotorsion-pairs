import WvpCpc.Transfer.Orthogonal
import Mathlib.Algebra.Category.ModuleCat.Projective

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If Ext¹(X,B) = 0, every map to B from the kernel of an epimorphism onto X extends to its source. -/
theorem ExtOrth.extend {B : C} (S : ShortComplex C) (hs : S.ShortExact) (h : ExtOrth S.X₃ B)
    (f : S.X₁ ⟶ B) : ∃ g : S.X₂ ⟶ B, S.f ≫ g = f := by
  letI : Mono S.f := hs.mono_f
  letI : Epi S.g := hs.epi_g
  let l := pushout.inl S.f f
  let r := pushout.inr S.f f
  let p : pushout S.f f ⟶ S.X₃ := pushout.desc S.g 0 (by simp)
  have lp : l ≫ p = S.g := by simp [l,p]
  have rp : r ≫ p = 0 := by simp [r,p]
  haveI : Mono r := inferInstanceAs (Mono (pushout.inr S.f f))
  haveI : Epi p := epi_of_epi_fac lp
  let E := ShortComplex.mk r p rp
  have he : E.ShortExact := ShortComplex.ShortExact.mk' (E.exact_of_g_is_cokernel
    (CokernelCofork.IsColimit.ofπ' p rp (fun k hk => by
      have hz : S.f ≫ l ≫ k = 0 := by
        rw [← assoc,show S.f ≫ l = f ≫ r from pushout.condition,assoc,hk,comp_zero]
      let d := hs.exact.desc (l ≫ k) hz
      refine ⟨d,pushout.hom_ext ?_ ?_⟩
      · change l ≫ p ≫ d = l ≫ k
        rw [← assoc,lp,hs.exact.g_desc]
      · change r ≫ p ≫ d = r ≫ k
        rw [← assoc,rp,zero_comp,hk]))) (inferInstanceAs (Mono r)) (inferInstanceAs (Epi p))
  obtain ⟨d,hd⟩ := h.retract E he (Iso.refl _) (Iso.refl _)
  refine ⟨l ≫ d,?_⟩
  rw [← assoc,show S.f ≫ l = f ≫ r from pushout.condition,assoc,show r ≫ d = 𝟙 _ from hd,comp_id]

/-- A projective presentation detects the vanishing of Ext¹. -/
theorem ExtOrth.of_extends (S : ShortComplex C) (hs : S.ShortExact) [Projective S.X₂]
    {B : C} (lift : ∀ f : S.X₁ ⟶ B, ∃ g : S.X₂ ⟶ B, S.f ≫ g = f) : ExtOrth S.X₃ B := by
  intro Z j p w he
  haveI : Mono (ShortComplex.mk j p w).f := he.mono_f
  haveI : Epi p := he.epi_g
  haveI : Epi S.g := hs.epi_g
  let k := Projective.factorThru S.g p
  have kp : k ≫ p = S.g := Projective.factorThru_comp _ _
  have hz : (S.f ≫ k) ≫ p = 0 := by rw [assoc,kp,S.zero]
  let b := he.exact.lift (S.f ≫ k) hz
  have bj : b ≫ j = S.f ≫ k := he.exact.lift_f _ _
  obtain ⟨g,hg⟩ := lift b
  have zero : S.f ≫ (k - g ≫ j) = 0 := by rw [Preadditive.comp_sub,← assoc,hg,bj,sub_self]
  let s := hs.exact.desc _ zero
  refine ⟨s,(cancel_epi S.g).mp ?_⟩
  rw [← assoc,hs.exact.g_desc,Preadditive.sub_comp,kp,assoc,w,comp_zero,sub_zero,comp_id]

/-- A lift of a commuting square from a projective presentation through an extension. -/
theorem ExtOrth.lift_presentation (S E : ShortComplex C) (hs : S.ShortExact) (he : E.ShortExact)
    [Projective S.X₂] (ho : ExtOrth S.X₃ E.X₁) (u : S.X₂ ⟶ E.X₃) (f : S.X₁ ⟶ E.X₂)
    (h : f ≫ E.g = S.f ≫ u) : ∃ g : S.X₂ ⟶ E.X₂, S.f ≫ g = f ∧ g ≫ E.g = u := by
  haveI : Mono E.f := he.mono_f
  haveI : Epi E.g := he.epi_g
  let v := Projective.factorThru u E.g
  have vg : v ≫ E.g = u := Projective.factorThru_comp _ _
  have hz : (f - S.f ≫ v) ≫ E.g = 0 := by rw [Preadditive.sub_comp,assoc,vg,h,sub_self]
  let b := he.exact.lift _ hz
  obtain ⟨g,hg⟩ := ho.extend S hs b
  refine ⟨v + g ≫ E.f,?_,?_⟩
  · rw [Preadditive.comp_add,← assoc,hg,show b ≫ E.f = _ from he.exact.lift_f _ _]
    abel
  · rw [Preadditive.add_comp,vg,assoc,E.zero,comp_zero,add_zero]

end Cotorsion
