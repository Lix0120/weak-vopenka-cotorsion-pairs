import WvpCpc.Transfer.Orthogonal
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Zorn

namespace Cotorsion.ModuleEnvelope
open CategoryTheory
universe r m
variable {R : Type r} [Ring R] {M : Type m} [AddCommGroup M] [Module R M]

private def Essential (N P : Submodule R M) : Prop :=
  ∀ x ∈ P, x ≠ 0 → ∃ r : R, r • x ∈ N ∧ r • x ≠ 0

private theorem maximal_essential (N : Submodule R M) :
    ∃ P, N ≤ P ∧ Maximal (Essential N) P := by
  apply zorn_le_nonempty₀ {P | Essential N P}
  · intro c hc hchain y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx₀
    obtain ⟨T,hT,hxT⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hchain.directedOn).mp hx
    exact hc hT x hxT hx₀
  · exact fun x hx h₀ => ⟨1, by simpa, by simpa⟩

private theorem maximal_disjoint (P : Submodule R M) :
    ∃ J, Maximal (fun J => Disjoint J P) J := by
  obtain ⟨J,_,h⟩ := zorn_le_nonempty₀ {J | Disjoint J P} (by
    intro c hc hchain y hy
    refine ⟨sSup c, Submodule.disjoint_def.mpr ?_, fun z hz => le_sSup hz⟩
    intro x hx hxP
    obtain ⟨T,hT,hxT⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hchain.directedOn).mp hx
    exact Submodule.disjoint_def.mp (hc hT) x hxT hxP) ⊥ disjoint_bot_left
  exact ⟨J,h⟩

private theorem exists_smul_add {P J : Submodule R M} (hJ : Maximal (fun J => Disjoint J P) J)
    {x : M} (hx : x ∉ J) : ∃ (r : R) (y : M), y ∈ J ∧ y + r • x ∈ P ∧ y + r • x ≠ 0 := by
  classical
  let T := J ⊔ Submodule.span R {x}
  have ht : ¬ Disjoint T P := by
    intro h
    have hTJ := hJ.2 h (show J ≤ T from le_sup_left)
    exact hx (hTJ (show x ∈ T from (show Submodule.span R {x} ≤ T from le_sup_right) (Submodule.mem_span_singleton_self x)))
  rw [Submodule.disjoint_def] at ht
  push_neg at ht
  obtain ⟨z, hz, hzP, hz₀⟩ := ht
  obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨r,y,hy,hzP,hz₀⟩

/-- CPC gives enough injectives in the universe of modules under consideration. -/
theorem enoughInjectives_of_cpc (h : CPC.{r,m}) (R : Type r) [Ring R] :
    EnoughInjectives (ModuleCat.{m} Rᵐᵒᵖ) := by
  let C := ModuleCat.{m} Rᵐᵒᵖ
  let B := fun J : C => ∀ A, ExtOrth A J
  have hAB : IsCotorsionPair (fun _ : C => True) B := by
    constructor
    · exact fun A => ⟨fun _ J hJ => hJ A, fun _ => trivial⟩
    · exact fun J => ⟨fun hJ A _ => hJ A, fun hJ A => hJ A trivial⟩
  constructor
  intro X
  obtain ⟨J,Q,j,p,w,hJ,_,hs⟩ := (h R _ B hAB X).2
  have inj : Injective J := ⟨fun {U V} a b hb => by
    let i := Limits.pushout.inr b a
    haveI : Mono i := inferInstanceAs (Mono (Limits.pushout.inr b a))
    let S := ShortComplex.mk i (Limits.cokernel.π i) (Limits.cokernel.condition i)
    have hS := ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (Limits.cokernelIsCokernel i))
      (inferInstanceAs (Mono i)) (inferInstanceAs (Epi (Limits.cokernel.π i)))
    obtain ⟨s,hs⟩ := ExtOrth.retract (hJ _) S hS (Iso.refl _) (Iso.refl _)
    refine ⟨Limits.pushout.inl b a ≫ s, ?_⟩
    change i ≫ s = 𝟙 _ at hs
    rw [← Category.assoc, Limits.pushout.condition, Category.assoc, hs, Category.comp_id]⟩
  exact ⟨{ J := J, injective := inj, f := j, mono := hs.mono_f }⟩

/-- Every module has an essential embedding into an injective module. -/
theorem exists_envelope (X : ModuleCat.{m} R) [EnoughInjectives (ModuleCat.{m} R)] :
    ∃ (I : ModuleCat.{m} R) (_ : Injective I) (j : X ⟶ I), Mono j ∧
      ∀ (Y : ModuleCat.{m} R) (f : I ⟶ Y), Mono (j ≫ f) → Mono f := by
  classical
  let I := Injective.under X
  let i := Injective.ι X
  let N := LinearMap.range i.hom
  obtain ⟨P,hnP,hP⟩ := maximal_essential N
  obtain ⟨J,hJ⟩ := maximal_disjoint P
  let u := J.mkQ.comp P.subtype
  have hu : Function.Injective u := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    have hJx : (x : I) ∈ J := (Submodule.Quotient.mk_eq_zero J).mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp hJ.1 x hJx x.2)))
  haveI : Injective (ModuleCat.of R I) := inferInstanceAs (Injective (Injective.under X))
  have hinj := Module.injective_module_of_injective_object R I
  obtain ⟨g,hg⟩ := hinj.out u hu P.subtype
  let e := g.comp J.mkQ
  have eP (x : I) (hx : x ∈ P) : e x = x := hg ⟨x,hx⟩
  have eJ (x : I) (hx : x ∈ J) : e x = 0 := by
    change g (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero J).mpr hx, map_zero]
  have hr : LinearMap.range e ≤ P := by
    have hr₁ : P ≤ LinearMap.range e := fun x hx => ⟨x, eP x hx⟩
    apply hP.2 _ hr₁
    intro z hz hz₀
    obtain ⟨x,rfl⟩ := hz
    have hx : x ∉ J := fun hx => hz₀ (eJ _ hx)
    obtain ⟨r,y,hy,hrP,hr₀⟩ := exists_smul_add hJ hx
    have eq : r • e x = y + r • x := by
      simpa [eJ _ hy] using eP _ hrP
    obtain ⟨s,hs,hs₀⟩ := hP.1 _ hrP hr₀
    exact ⟨s * r, by rwa [mul_smul,eq], by rwa [mul_smul,eq]⟩
  let E := ModuleCat.of R P
  let incl : E ⟶ I := ModuleCat.ofHom P.subtype
  let ret : I ⟶ E := ModuleCat.ofHom (e.codRestrict P (fun x => hr ⟨x,rfl⟩))
  have ir : incl ≫ ret = 𝟙 E := by ext x; exact eP _ x.2
  have hE : Injective E := ⟨fun {U V} a b hb => by
    refine ⟨Injective.factorThru (a ≫ incl) b ≫ ret, ?_⟩
    rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, ir, Category.comp_id]⟩
  let j : X ⟶ E := ModuleCat.ofHom (i.hom.codRestrict P (fun x => hnP ⟨x,rfl⟩))
  have ji : j ≫ incl = i := rfl
  haveI : Mono i := inferInstanceAs (Mono (Injective.ι X))
  refine ⟨E,hE,j,mono_of_mono_fac ji, ?_⟩
  intro Y f hjf
  apply (ModuleCat.mono_iff_injective f).mpr
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  by_contra hx₀
  have hxE : (x : I) ≠ 0 := fun h => hx₀ (Subtype.ext h)
  obtain ⟨r,⟨z,hz⟩,hr₀⟩ := hP.1 x x.2 hxE
  have eq : j z = r • x := Subtype.ext hz
  have hz₀ : (j ≫ f) z = 0 := by change f.hom (j z) = 0; rw [eq, map_smul, hx, smul_zero]
  have hzz := (ModuleCat.mono_iff_injective _).mp hjf (hz₀.trans (map_zero (j ≫ f).hom).symm)
  exact hr₀ (by rw [← hz, hzz, map_zero])

end Cotorsion.ModuleEnvelope
