import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {L : C ⥤ D} {Γ : D ⥤ C} [PreservesFiniteLimits L]

/-- An injective envelope of ΓX is in the image of Γ. -/
private theorem isIso_unit_of_envelope (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)]
    {X : D} {I : C} [Injective I] (j : Γ.obj X ⟶ I) [Mono j]
    (hj : ∀ (Y : C) (f : I ⟶ Y), Mono (j ≫ f) → Mono f) : IsIso (adj.unit.app I) := by
  letI := adj.isRightAdjoint
  haveI : Mono (L.map j) := preserves_mono_of_preservesLimit L j
  haveI : Mono (Γ.map (L.map j)) := preserves_mono_of_preservesLimit Γ _
  haveI : IsIso (adj.unit.app (Γ.obj X)) := by rw [← adj.inv_counit_map]; infer_instance
  have nj : j ≫ adj.unit.app I = adj.unit.app _ ≫ Γ.map (L.map j) := adj.unit.naturality j
  haveI : Mono (adj.unit.app I) := hj _ _ (nj.symm ▸ inferInstance)
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 I) (adj.unit.app I)
  have hη : adj.unit.app (Γ.obj (L.obj I)) = Γ.map (L.map (adj.unit.app I)) := by
    apply (cancel_mono (Γ.map (adj.counit.app (L.obj I)))).mp
    rw [adj.right_triangle_components, ← Γ.map_comp]
    simp
  refine ⟨⟨r, hr, ?_⟩⟩
  calc
    r ≫ adj.unit.app I = adj.unit.app _ ≫ Γ.map (L.map r) := adj.unit.naturality r
    _ = 𝟙 _ := by
      change adj.unit.app (Γ.obj (L.obj I)) ≫ _ = _
      rw [hη, ← Γ.map_comp, ← L.map_comp, hr]
      simp

/-- Enough injectives in an exact localization of a category with injective envelopes. -/
theorem enoughInjectives_of_localization (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)]
    (H : ∀ X : C, ∃ (I : C) (_ : Injective I) (j : X ⟶ I), Mono j ∧
      ∀ (Y : C) (f : I ⟶ Y), Mono (j ≫ f) → Mono f) : EnoughInjectives D where
  presentation X := by
    letI := adj.isRightAdjoint
    letI := adj.faithful_R_of_epi_counit_app
    letI := adj.full_R_of_isSplitMono_counit_app
    obtain ⟨I,hI,j,hj,he⟩ := H (Γ.obj X)
    letI := hI
    letI := hj
    haveI := isIso_unit_of_envelope adj j he
    haveI : Injective (Γ.obj (L.obj I)) := Injective.of_iso (asIso (adj.unit.app I)) hI
    have hLI : Injective (L.obj I) := by
      constructor
      intro Y Z f m hm
      haveI : Mono (Γ.map m) := preserves_mono_of_preservesLimit Γ m
      obtain ⟨g,hg⟩ := Injective.factors (Γ.map f) (Γ.map m)
      exact ⟨Γ.preimage g, Γ.map_injective (by simpa using hg)⟩
    haveI : Mono (L.map j) := preserves_mono_of_preservesLimit L j
    exact ⟨⟨L.obj I, hLI, inv (adj.counit.app X) ≫ L.map j, inferInstance⟩⟩

end Cotorsion
