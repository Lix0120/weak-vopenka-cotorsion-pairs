import Mathlib.Algebra.Category.ModuleCat.Images
import WvpCpc.GraphGroups.Corner
import WvpCpc.Tower.Linearization

namespace Cotorsion.CategoryRing
open CategoryTheory CategoryTheory.Category
universe c v m
variable {C : Type c} [Category.{v} C] {M : ModuleCat.{m} ℤᵐᵒᵖ} (ρ : ring C ≃+* End M)

noncomputable abbrev arrowMap {X Y : C} (f : X ⟶ Y) : M ⟶ M := ρ (elem f)

@[reassoc (attr := simp)] theorem arrowMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrowMap ρ f ≫ arrowMap ρ g = arrowMap ρ (f ≫ g) := by
  change ρ (elem g) * ρ (elem f) = _
  rw [← ρ.map_mul,elem_mul]

/-- The image of the idempotent indexed by `X`. -/
noncomputable abbrev imageObj (X : C) : ModuleCat.{m} ℤᵐᵒᵖ :=
  ModuleCat.image (arrowMap ρ (𝟙 X))

noncomputable def inclusion (X : C) : imageObj ρ X ⟶ M :=
  ModuleCat.image.ι (arrowMap ρ (𝟙 X))

noncomputable def projection (X : C) : M ⟶ imageObj ρ X :=
  ModuleCat.factorThruImage (arrowMap ρ (𝟙 X))

@[reassoc (attr := simp)] theorem projection_inclusion (X : C) :
    projection ρ X ≫ inclusion ρ X = arrowMap ρ (𝟙 X) := rfl

@[reassoc (attr := simp)] theorem inclusion_projection (X : C) :
    inclusion ρ X ≫ projection ρ X = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨_,y,rfl⟩
  apply Subtype.ext
  exact congrArg (fun f : M ⟶ M => f y) ((arrowMap_comp ρ (𝟙 X) (𝟙 X)).trans (by rw [id_comp]))

@[reassoc (attr := simp)] theorem arrowMap_projection (X : C) :
    arrowMap ρ (𝟙 X) ≫ projection ρ X = projection ρ X := by
  rw [← projection_inclusion, assoc, inclusion_projection, comp_id]

@[reassoc (attr := simp)] theorem inclusion_arrowMap (X : C) :
    inclusion ρ X ≫ arrowMap ρ (𝟙 X) = inclusion ρ X := by
  rw [← projection_inclusion, ← assoc, inclusion_projection, id_comp]

/-- The functor on the small category represented by the category ring. -/
noncomputable def imageFunctor : C ⥤ ModuleCat.{m} ℤᵐᵒᵖ where
  obj := imageObj ρ
  map {X Y} f := inclusion ρ X ≫ arrowMap ρ f ≫ projection ρ Y
  map_id X := by simp
  map_comp {X Y Z} f g := by simp

private theorem extend_linearize (X Y : C) (z : FreeAbelianGroup (X ⟶ Y)) :
    projection ρ X ≫ linearize (imageFunctor ρ) X Y z ≫ inclusion ρ Y = ρ (embed X Y z) := by
  induction z using FreeAbelianGroup.induction_on with
  | C0 => simp
  | C1 f =>
    change projection ρ X ≫ (FreeAbelianGroup.lift _) (FreeAbelianGroup.of f) ≫ inclusion ρ Y = _
    rw [FreeAbelianGroup.lift.of, show embed X Y (FreeAbelianGroup.of f) = elem f from FreeAbelianGroup.lift.of _ _]
    change projection ρ X ≫ (inclusion ρ X ≫ arrowMap ρ f ≫ projection ρ Y) ≫ inclusion ρ Y = _
    simp [assoc]
  | Cn _ h => simp only [map_neg,Preadditive.neg_comp,Preadditive.comp_neg,h]
  | Cp _ _ ha hb => simp only [map_add,Preadditive.add_comp,Preadditive.comp_add,ha,hb]

private theorem extend_injective (X Y : C) :
    Function.Injective (fun f : imageObj ρ X ⟶ imageObj ρ Y => projection ρ X ≫ f ≫ inclusion ρ Y) := by
  intro f g h
  simpa using congrArg (fun k : M ⟶ M => inclusion ρ X ≫ k ≫ projection ρ Y) h

/-- The hom groups of the idempotent images are the free abelian groups on the
hom sets of the small category (Przeździecki, Lemma 3.7). -/
theorem imageFunctor_hom_bijective (X Y : C) :
    Function.Bijective (linearize (imageFunctor ρ) X Y) := by
  constructor
  · intro x y h
    apply (cornerEquiv X Y).injective
    apply Subtype.ext
    apply ρ.injective
    exact (extend_linearize ρ X Y x).symm.trans ((congrArg (fun f => projection ρ X ≫ f ≫ inclusion ρ Y) h).trans
      (extend_linearize ρ X Y y))
  · intro f
    let r := ρ.symm (projection ρ X ≫ f ≫ inclusion ρ Y)
    have hr : r ∈ corner X Y := by
      change idem Y * r * idem X = r
      apply ρ.injective
      rw [map_mul, map_mul, show ρ r = _ from ρ.apply_symm_apply _]
      change arrowMap ρ (𝟙 X) ≫ (projection ρ X ≫ f ≫ inclusion ρ Y) ≫ arrowMap ρ (𝟙 Y) = _
      simp
    obtain ⟨z,hz⟩ := (cornerEquiv X Y).surjective ⟨r,hr⟩
    have he : embed X Y z = r := congrArg Subtype.val hz
    refine ⟨z,extend_injective ρ X Y ?_⟩
    change projection ρ X ≫ linearize (imageFunctor ρ) X Y z ≫ inclusion ρ Y = _
    rw [extend_linearize, he, ρ.apply_symm_apply]

end Cotorsion.CategoryRing
