import WvpCpc.Transfer.Precover
import WvpCpc.Transfer.Cokernel
import WvpCpc.Transfer.Orthogonal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

namespace Cotorsion.Transfer
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped ZeroObject
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (L : C ⥤ D) [L.PreservesZeroMorphisms] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- In an extension of `V` by `(0 → 0 → B)`, the image of the inclusion under
`F` is monic whenever `L V` is exact. -/
theorem mono_of_exact {B : C} {W V : ShortComplex C}
    (j : (lastDegree C).obj B ⟶ W) (p : W ⟶ V) (w : j ≫ p = 0)
    (hs : (ShortComplex.mk j p w).ShortExact) (hv : (V.map L).Exact) :
    Mono ((cokernelFunctor C ⋙ L).map j) := by
  let S := ShortComplex.mk j p w
  obtain ⟨h₁, h₂, h₃⟩ := (shortExact_iff_degreewise S).mp hs
  haveI : IsIso p.τ₁ := h₁.isIso_g_iff.mpr (isZero_zero _)
  haveI : IsIso p.τ₂ := h₂.isIso_g_iff.mpr (isZero_zero _)
  haveI : Mono j.τ₃ := h₃.mono_f
  let a := L.map W.f
  let d := L.map W.g
  let q := L.map p.τ₃
  have wa : a ≫ d = 0 := by simp [a, d, ← L.map_comp]
  have wj : L.map j.τ₃ ≫ q = 0 := by
    rw [← L.map_comp, show j.τ₃ ≫ p.τ₃ = 0 from congrArg ShortComplex.Hom.τ₃ w, L.map_zero]
  let T := ShortComplex.mk a (d ≫ q) (by rw [← assoc, wa, zero_comp])
  let e : T ≅ V.map L := ShortComplex.isoMk (asIso (L.map p.τ₁)) (asIso (L.map p.τ₂)) (Iso.refl _)
    (by change L.map p.τ₁ ≫ L.map V.f = L.map W.f ≫ L.map p.τ₂; rw [← L.map_comp, ← L.map_comp, p.comm₁₂])
    (by change L.map p.τ₂ ≫ L.map V.g = (L.map W.g ≫ L.map p.τ₃) ≫ 𝟙 _; rw [comp_id, ← L.map_comp, ← L.map_comp, p.comm₂₃])
  have ex := ShortComplex.exact_of_iso e.symm hv
  haveI := preserves_mono_of_preservesLimit L j.τ₃
  haveI : Mono (L.map j.τ₃ ≫ cokernel.π d) := mono_to_cokernel _ q a d wj wa ex
  let u := PreservesCokernel.iso L W.g
  let k := cokernel.π ((lastDegree C).obj B).g
  haveI : IsIso k := inferInstanceAs (IsIso (cokernel.π (0 : (0 : C) ⟶ B)))
  have hk : L.map k ≫ (cokernelFunctor C ⋙ L).map j ≫ u.hom = L.map j.τ₃ ≫ cokernel.π d := by
    rw [Functor.comp_map, ← assoc, ← L.map_comp]
    change L.map (cokernel.π _ ≫ cokernel.map _ _ j.τ₂ j.τ₃ j.comm₂₃.symm) ≫ _ = _
    simp [u, d]
  have eq : (cokernelFunctor C ⋙ L).map j ≫ u.hom = inv (L.map k) ≫ L.map j.τ₃ ≫ cokernel.π d := by
    rw [← hk, IsIso.inv_hom_id_assoc]
  haveI : Mono ((cokernelFunctor C ⋙ L).map j ≫ u.hom) := by rw [eq]; infer_instance
  apply mono_of_mono _ u.hom

/-- For the adjoint of the extension inclusion, `L V` is exact. -/
theorem exact_V (K : ShortComplex C) {Z : C} {X : D} (h : K.X₃ ⟶ Z) (w : K.g ≫ h = 0)
    (ε : L.obj Z ≅ X) (i : L.obj (cokernel K.g) ⟶ X) [Mono i]
    (eq : L.map h ≫ ε.hom = L.map (cokernel.π K.g) ≫ i) : ((V K h w).map L).Exact := by
  let c := PreservesCokernel.iso L K.g
  have eq' : L.map h = L.map (cokernel.π K.g) ≫ i ≫ ε.inv := by rw [← assoc, ← eq]; simp
  apply (ShortComplex.exact_iff_mono_cokernel_desc _).mpr
  have hb : cokernel.desc (L.map K.g) (L.map h) ((V K h w).map L).zero =
      c.inv ≫ i ≫ ε.inv := by
    apply (cancel_epi (cokernel.π (L.map K.g))).mp
    rw [cokernel.π_desc, ← assoc, PreservesCokernel.iso_inv, π_comp_cokernelComparison, eq']
  change Mono (cokernel.desc (L.map K.g) (L.map h) _)
  rw [hb]
  infer_instance

/-- The cokernel of `L h` is the quotient of the extension. -/
noncomputable def cokernelVIso (K : ShortComplex C) {Z : C} {X A : D}
    (h : K.X₃ ⟶ Z) (ε : L.obj Z ≅ X) (i : L.obj (cokernel K.g) ⟶ X)
    (p : X ⟶ A) (w : i ≫ p = 0) (he : (ShortComplex.mk i p w).ShortExact)
    (eq : L.map h ≫ ε.hom = L.map (cokernel.π K.g) ≫ i) : L.obj (cokernel h) ≅ A := by
  haveI := he.epi_g
  haveI : Epi p := he.epi_g
  haveI := preserves_epi_of_preservesColimit L (cokernel.π K.g)
  have wh : L.map h ≫ ε.hom ≫ p = 0 := by rw [← assoc, eq, assoc, w, comp_zero]
  have wi : i ≫ ε.inv ≫ cokernel.π (L.map h) = 0 := by
    apply (cancel_epi (L.map (cokernel.π K.g))).mp
    rw [← assoc, ← eq, assoc, ε.hom_inv_id_assoc, cokernel.condition, comp_zero]
  let b := cokernel.desc (L.map h) (ε.hom ≫ p) wh
  let a := he.exact.desc (ε.inv ≫ cokernel.π (L.map h)) wi
  have hb : cokernel.π (L.map h) ≫ b = ε.hom ≫ p := cokernel.π_desc _ _ _
  have ha : p ≫ a = ε.inv ≫ cokernel.π (L.map h) := he.exact.g_desc _ _
  refine PreservesCokernel.iso L h ≪≫ ⟨b, a, ?_, ?_⟩
  · apply (cancel_epi (cokernel.π (L.map h))).mp
    rw [← assoc, hb, assoc, ha, ε.hom_inv_id_assoc, comp_id]
  · apply (cancel_epi p).mp
    rw [← assoc, ha, assoc, hb, ε.inv_hom_id_assoc, comp_id]

/-- The object `FK` is in the right class in Lemma 4.2. -/
theorem right_class {Γ : D ⥤ C} (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)]
    {A B : D → Prop} (hAB : IsCotorsionPair A B) (K : ShortComplex C)
    (hK : ∀ V : ShortComplex C, (∀ Y, B Y → ExtOrth V ((Γ ⋙ lastDegree C).obj Y)) →
      ExtOrth V K) : B ((cokernelFunctor C ⋙ L).obj K) := by
  apply (hAB.right_iff _).mpr
  intro A₀ hA Z i p w he
  let F := cokernelFunctor C ⋙ L
  let q := L.map (cokernel.π K.g)
  let h := adj.homEquiv _ _ (q ≫ i)
  let ε := asIso (adj.counit.app Z)
  have eq : L.map h ≫ ε.hom = q ≫ i := by
    exact (adj.homEquiv _ _).symm_apply_apply _
  have wh : K.g ≫ h = 0 := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_left_symm]
    change L.map K.g ≫ (adj.homEquiv _ _).symm (adj.homEquiv _ _ (q ≫ i)) = _
    rw [Equiv.symm_apply_apply]
    change L.map K.g ≫ L.map (cokernel.π K.g) ≫ i = _
    rw [← assoc, ← L.map_comp, cokernel.condition, L.map_zero, zero_comp,
      Adjunction.homEquiv_symm_apply, L.map_zero, zero_comp]
  haveI : Mono i := he.mono_f
  let V₀ := V K h wh
  have eA : F.obj V₀ ≅ A₀ := cokernelVIso L K h ε i p w he eq
  have hV : ∀ Y, B Y → ExtOrth V₀ ((Γ ⋙ lastDegree C).obj Y) := by
    intro Y hY W j v wv hv
    have ho : ExtOrth A₀ Y := (hAB.left_iff A₀).mp hA Y hY
    haveI := transferCounit_isIso C adj Y
    apply split_of_map_mono (transferAdjunction C adj) (ho.of_iso eA.symm (Iso.refl _)) j v wv hv
    exact mono_of_exact L j v wv hv (exact_V L K h wh ε i eq)
  have hVK : ExtOrth V₀ K := hK V₀ hV
  obtain ⟨r, hr⟩ := hVK.retract (extension K h wh) (extension_shortExact K h wh)
    (Iso.refl _) (Iso.refl _)
  let eZ : F.obj (E K h) ≅ Z := L.mapIso (cokernelEIso K h) ≪≫ ε
  have hi : F.map (inclusion K h wh) ≫ eZ.hom = i := by
    haveI := preserves_epi_of_preservesColimit L (cokernel.π K.g)
    apply (cancel_epi q).mp
    change L.map (cokernel.π K.g) ≫ L.map ((cokernelFunctor C).map _) ≫
      L.map (cokernelEIso K h).hom ≫ ε.hom = q ≫ i
    rw [← assoc, ← L.map_comp, ← assoc, ← L.map_comp, assoc, cokernel_inclusion, eq]
  have hir : i ≫ eZ.inv ≫ F.map r = 𝟙 _ := by
    rw [← hi, assoc, eZ.hom_inv_id_assoc, ← F.map_comp]
    change (extension K h wh).f ≫ r = 𝟙 _ at hr
    rw [show inclusion K h wh ≫ r = 𝟙 _ from hr, F.map_id]
  let split := ShortComplex.Splitting.ofExactOfRetraction _ he.exact _ hir he.epi_g
  exact ⟨split.s, split.s_g⟩

end Cotorsion.Transfer
