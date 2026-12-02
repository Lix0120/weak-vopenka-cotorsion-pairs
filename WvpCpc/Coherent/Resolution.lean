import WvpCpc.Coherent.Summands
import WvpCpc.Coherent.Representable

namespace Cotorsion.Coherent
open CategoryTheory Cardinal OneRing Generic
universe u
variable {A : Type u} [Ring A]
noncomputable section

def Resolution (S : Type u) [Ring S] (N : ModuleCat.{u} Sᵐᵒᵖ) :=
  ∃ (i : ModuleCat.of Sᵐᵒᵖ S ⟶ ModuleCat.of Sᵐᵒᵖ S) (p : ModuleCat.of Sᵐᵒᵖ S ⟶ N)
    (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact

theorem Resolution.cyclic {S : Type u} [Ring S] {N : ModuleCat.{u} Sᵐᵒᵖ} (h : Resolution S N) :
    ∃ x : N, Submodule.span Sᵐᵒᵖ {x} = ⊤ := by
  obtain ⟨i,p,w,hs⟩ := h
  refine ⟨p 1,Submodule.eq_top_iff'.mpr fun y => ?_⟩
  obtain ⟨s,rfl⟩ := hs.moduleCat_surjective_g y
  apply Submodule.mem_span_singleton.mpr
  exact ⟨MulOpposite.op s,by rw [← p.hom.map_smul]; change p (1*s) = _; rw [one_mul]⟩

variable {X N : ModuleCat.{u} A} {I : Type u} [Infinite I]

theorem resolution_of_summand (p : X ⟶ N) (hp : Function.Surjective p)
    (i : X →ₗ[A] A) (r : A →ₗ[A] X) (split : r.comp i = LinearMap.id)
    (hzero : ∀ f : ModuleCat.of A (LinearMap.ker p.hom) ⟶ N, f = 0) :
    let G := Copower A (LinearMap.ker p.hom) I
    Resolution (Module.End A G) (phiObj G N) := by
  let J := LinearMap.ker p.hom
  let G := Copower A J I
  let Z := ModuleCat.of A (X × G)
  let W := ModuleCat.of A (J × G)
  let l : W ⟶ Z := ModuleCat.ofHom (LinearMap.prodMap J.subtype LinearMap.id)
  let q : Z ⟶ N := ModuleCat.ofHom (p.hom.comp (LinearMap.fst A X G))
  have z : l ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.1.prop)
  have hq : Function.Surjective q := fun y => by obtain ⟨x,h⟩ := hp y; exact ⟨(x,0),h⟩
  have hs : (ShortComplex.mk l q z).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr hq)
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact x.1.prop
      · intro x hx
        exact ⟨(⟨x.1,hx⟩,x.2),rfl⟩
    · intro x y h
      change (x.1.val,x.2) = (y.1.val,y.2) at h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : X × G => z.2) h)
  obtain ⟨w,hw⟩ := phi_shortExact G l q z hs (phiMap_surjective q hq hzero)
  let e₁ : (J × G) ≃ₗ[A] G := absorb I (LinearMap.inr A A J) (LinearMap.snd A A J) (LinearMap.ext fun _ => rfl)
  let e₂ : (X × G) ≃ₗ[A] G := absorb I ((LinearMap.inl A A J).comp i) (r.comp (LinearMap.fst A A J))
    (LinearMap.ext fun x => LinearMap.congr_fun split x)
  let a : phiObj G W ≅ ModuleCat.of (Module.End A G)ᵐᵒᵖ (Module.End A G) :=
    LinearEquiv.toModuleIso (postEquiv G e₁ ≪≫ₗ rightRegular G)
  let b : phiObj G Z ≅ ModuleCat.of (Module.End A G)ᵐᵒᵖ (Module.End A G) :=
    LinearEquiv.toModuleIso (postEquiv G e₂ ≪≫ₗ rightRegular G)
  let l' := a.inv ≫ phiMap G l ≫ b.hom
  let q' := b.inv ≫ phiMap G q
  have z' : l' ≫ q' = 0 := by simp [l',q',w]
  let e : ShortComplex.mk (phiMap G l) (phiMap G q) w ≅ ShortComplex.mk l' q' z' :=
    ShortComplex.isoMk a b (Iso.refl _) (by simp [l']) (by simp [q'])
  exact ⟨l',q',z',ShortComplex.shortExact_of_iso e hw⟩

end
end Cotorsion.Coherent
