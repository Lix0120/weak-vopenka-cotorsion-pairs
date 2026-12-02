/-
Copyright (c) 2025 Markus Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
Copyright (c) 2020 Bhavik Mehta. All rights reserved.
Additional authors: Bhavik Mehta, Joël Riou.
Source: mathlib4, commit 0b9779515e12f6c25d12131a542a45e47a219fe3.
Modified for the mathlib version in WvpCpc.
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq
import WvpCpc.GabrielPopescu.Pullbacks

/-!
# Pullbacks of connected colimits

Let `J` be connected, let `C` have pullbacks and exact colimits of shape `J`, and let
`c` be a colimit cocone on `F : J ⥤ C`. For `f : X ⟶ c.pt`, the pullbacks of
`c.ι.app j` along `f` give a colimit cocone with vertex `X`.
Thus, the pullback legs are jointly epimorphic. For `g h : c.pt ⟶ Y`, equality of
`f ≫ g` and `f ≫ h` on each leg gives `f ≫ g = f ≫ h`.

For a discrete diagram of two copies of `ℤ`, let `f : ℤ ⟶ ℤ ⊕ ℤ` be the diagonal
and let `g = 𝟙 (ℤ ⊕ ℤ)`. Both pullbacks along the summand inclusions are zero,
and `f ≫ g ≠ 0`.
-/

universe w' w v u

namespace CategoryTheory.Limits

variable {J : Type w} [Category.{w'} J] [IsConnected J] {C : Type u} [Category.{v} C]

noncomputable section

section
variable [HasColimitsOfShape J C]

/-- Let `c` be a cocone on `F : J ⥤ C`, with `J` connected. If `colimMap c.ι` is an isomorphism, `c`
is a colimit cocone. The converse is `IsColimit.isIso_colimMap_ι`. -/
def Cocone.isColimitOfIsIsoColimMapι {F : J ⥤ C}  (c : Cocone F)
    [IsIso (colimMap c.ι)] : IsColimit c :=
  IsColimit.ofIsoColimit (colimit.isColimit _) (Cocones.ext (asIso (colimMap c.ι) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone J c.pt)) (by simp))

theorem IsColimit.isIso_colimMap_ι {F : J ⥤ C}  {c : Cocone F} (hc : IsColimit c) :
    IsIso (colimMap c.ι) := by
  suffices colimMap c.ι = ((colimit.isColimit _).coconePointUniqueUpToIso hc ≪≫
      (isColimitConstCocone J c.pt).coconePointUniqueUpToIso (colimit.isColimit _)).hom by
    rw [this]; infer_instance
  ext j
  simp only [ι_colimMap, Functor.const_obj_obj, colimit.cocone_x, Iso.trans_hom,
    colimit.comp_coconePointUniqueUpToIso_hom_assoc]
  congr 1
  simp [← Iso.comp_inv_eq_id]

end

/-- Let `J` be connected and suppose `C` has exact colimits of shape `J`. For a colimit cocone `c`
and `f : X ⟶ c.pt`, the pullbacks of the legs of `c` along `f` give a colimit cocone with vertex
`X`. -/
noncomputable def IsColimit.pullbackOfHasExactColimitsOfShape [HasPullbacks C]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) {X : C} (f : X ⟶ c.pt) :
    IsColimit (Cocone.mk _ (pullback.snd c.ι ((Functor.const J).map f))) := by
  suffices IsIso (colimMap (pullback.snd c.ι ((Functor.const J).map f))) from
    Cocone.isColimitOfIsIsoColimMapι _
  have hpull := colim.map_isPullback (IsPullback.of_hasPullback c.ι ((Functor.const J).map f))
  dsimp only [colim_obj, colim_map] at hpull
  have := hc.isIso_colimMap_ι
  have := hpull.hasPullback
  rw [← hpull.isoPullback_hom_snd]
  infer_instance

/-- Equality of composites through a connected colimit is given by equality on the pullbacks along
its inclusions. -/
theorem IsColimit.pullback_hom_ext [HasPullbacks C] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) {X Y : C}
    {f : X ⟶ c.pt} {g h : c.pt ⟶ Y}
    (hf : ∀ j, pullback.snd (c.ι.app j) f ≫ f ≫ g = pullback.snd (c.ι.app j) f ≫ f ≫ h) :
    f ≫ g = f ≫ h := by
  refine (hc.pullbackOfHasExactColimitsOfShape f).hom_ext (fun j => ?_)
  rw [← cancel_epi (pullbackObjIso _ _ _).inv]
  simpa using hf j

/-- A composite through a connected colimit is zero if its pullbacks along the inclusions are zero. -/
theorem IsColimit.pullback_zero_ext [HasZeroMorphisms C] [HasPullbacks C] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) {X Y : C}
    {f : X ⟶ c.pt} {g : c.pt ⟶ Y} (hf : ∀ j, pullback.snd (c.ι.app j) f ≫ f ≫ g = 0) :
    f ≫ g = 0 := by
  suffices f ≫ g = f ≫ 0 by simpa
  exact hc.pullback_hom_ext (by simpa using hf)

end
end CategoryTheory.Limits
