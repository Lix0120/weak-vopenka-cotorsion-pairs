import WvpCpc.GBC.MaterialAbelian
import WvpCpc.GBC.ComplexMaterialCPC
import WvpCpc.GBC.EnoughInjectives
import WvpCpc.Transfer.Orthogonal

namespace Cotorsion.GBC.MaterialModuleCat
open InternalModule CategoryTheory CategoryTheory.Limits
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

private theorem injective_of_orthogonal {D : Type*} [Category D] [Abelian D] (I : D) (ort : ∀ X, ExtOrth X I) : Injective I := by
  constructor
  intro U V a b hb
  let i := pushout.inr b a
  haveI : Mono i := inferInstanceAs (Mono (pushout.inr b a))
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hs := ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel i))
    (inferInstanceAs (Mono i)) (inferInstanceAs (Epi (cokernel.π i)))
  obtain ⟨s,es⟩ := ExtOrth.retract (ort _) S hs (Iso.refl _) (Iso.refl _)
  refine ⟨pushout.inl b a ≫ s, ?_⟩
  change i ≫ s=𝟙 I at es
  rw [← Category.assoc,pushout.condition,Category.assoc,es,Category.comp_id]

theorem exists_essential_injective (A : RingAxioms h R) (X : MaterialModuleCat h R) :
    ∃ (I : MaterialModuleCat h R) (_ : Injective I) (j : X ⟶ I), Mono j ∧
      ∀ (Y : MaterialModuleCat h R) (f : I ⟶ Y), Mono (j ≫ f) → Mono f := by
  letI := abelian A
  obtain ⟨E,extn,maxi⟩ := maximal_essential_extension A X.module
  let I : MaterialModuleCat h R := ⟨E,extn.module⟩
  let j : X ⟶ I := ⟨h.identity (X.fields 0),mem_homs.2 (extn.inclusion.linear X.module)⟩
  have hI : Injective I := by
    apply injective_of_orthogonal
    intro Y
    apply (extOrth_iff_internal A (fun _=>∅) Y I).2
    apply orthogonal_of_no_proper_essential A extn.module _ _ Y.module
    intro Z i hZ lin mono ess z hz
    by_contra! proper
    obtain ⟨T,bt,inc,ne⟩ := extn.larger A X.module hZ lin mono ess ⟨z,hz,proper⟩
    exact ne (maxi T bt inc)
  have inj : Mono j := mono_of_injective j ⟨(linear j).func,fun x mx y my eq=>by
    change h.value (h.identity (X.fields 0)) x=h.value (h.identity (X.fields 0)) y at eq
    simpa only [h.identity_value mx,h.identity_value my] using eq⟩
  refine ⟨I,hI,j,inj,?_⟩
  intro Y f m
  let m' := (mono_iff_injective A (j ≫ f)).1 m
  apply mono_of_injective f
  refine ⟨(linear f).func,(linear f).injective_of_kernel extn.module Y.module ?_⟩
  intro y hy eq
  by_contra ne
  obtain ⟨a,ma,x,mx,ex,nz⟩ := extn.essential y hy ne
  have jf : h.value (j ≫ f).1 x=Y.fields 1 := by
    rw [comp_val,h.compose_value (linear j).func mx]
    change h.value f.1 (h.value (h.identity (X.fields 0)) x)=Y.fields 1
    rw [← ex,(linear f).map_smul _ ma _ hy,eq,Y.module.smul_zero _ ma]
  have xn := m'.inj x mx (X.fields 1) X.module.zero_mem (jf.trans ((linear (j ≫ f)).map_zero h X.module Y.module).symm)
  exact nz (xn ▸ (linear j).map_zero h X.module I.module)

end
end Cotorsion.GBC.MaterialModuleCat
