import WvpCpc.OneRing.Components
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Cotorsion.Generic
open CategoryTheory Opposite OneRing Classical
universe u
variable {C : Type u} [SmallCategory C]

noncomputable abbrev point (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ Type u := (Functor.const _).obj PUnit.{u+1}
noncomputable def ModuleOf (P : Cᵒᵖ ⥤ Type u) := ModuleCat.of (algebra C)ᵐᵒᵖ (Realization P)
noncomputable def toPoint {P : Cᵒᵖ ⥤ Type u} : P ⟶ point C where
  app _ _ := PUnit.unit
noncomputable def aug (P : Cᵒᵖ ⥤ Type u) : ModuleOf P ⟶ ModuleOf (point C) := ModuleCat.ofHom (realizeMap toPoint)
noncomputable def kerAug (P : Cᵒᵖ ⥤ Type u) := ModuleCat.of (algebra C)ᵐᵒᵖ (LinearMap.ker (aug P).hom)

theorem aug_surjective (P : Cᵒᵖ ⥤ Type u) (hp : ∀ c, Nonempty (P.obj c)) : Function.Surjective (aug P) := by
  intro v
  induction v using vector_induction with
  | hz => exact ⟨0,map_zero _⟩
  | ha x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | hs v => exact ⟨delta ⟨v.1,(hp _).some⟩,by cases v with | mk c a => cases a; exact realizeMap_delta _ _⟩

variable (P : Cᵒᵖ ⥤ Type u)
theorem augmentation_component (c : C) (x : Vector (P.obj (op c))) :
    aug P (componentIn P c x) =
      (Finsupp.single ⟨c,PUnit.unit⟩ (Augmentation.aug _ x) : Realization (point C)) := by
  induction x using vector_induction with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,Finsupp.single_add]
  | hs b =>
    rw [componentIn_delta]
    change realizeMap toPoint (delta _) = _
    rw [realizeMap_delta]
    simp [delta,toPoint]

noncomputable def kernelComponent (c : C) :
    corner (kerAug P) c ≃+ LinearMap.ker (Augmentation.aug (P.obj (op c))) where
  toFun x := ⟨componentOut P c x.val.val,by
    have he := augmentation_component P c (componentOut P c x.val.val)
    rw [in_out] at he
    have fixed := congrArg Subtype.val x.prop
    change arr (𝟙 c) • x.val.val = x.val.val at fixed
    rw [fixed,x.val.prop] at he
    exact Finsupp.single_eq_zero.mp he.symm⟩
  invFun x := ⟨⟨componentIn P c x.val,by
    change aug P _ = 0
    rw [augmentation_component,x.prop,Finsupp.single_zero]⟩,by
    apply Subtype.ext
    change arr (𝟙 c) • componentIn _ _ _ = _
    rw [← in_out,out_in]⟩
  left_inv x := Subtype.ext (Subtype.ext ((in_out _ _ _).trans (congrArg Subtype.val x.prop)))
  right_inv x := Subtype.ext (out_in _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem kernelComponent_res {c d : C} (a : c ⟶ d) (x : corner (kerAug P) d) :
    (kernelComponent P c (cornerPull (kerAug P) a x)).val =
      Finsupp.lmapDomain k k (P.map a.op) (kernelComponent P d x).val := by
  change componentOut _ c (arr a • x.val.val) = _
  have he : componentIn P d (componentOut _ d x.val.val) = x.val.val :=
    (in_out _ _ _).trans (congrArg Subtype.val x.prop)
  rw [← he,arr_componentIn,out_in]
  rfl

end Cotorsion.Generic
