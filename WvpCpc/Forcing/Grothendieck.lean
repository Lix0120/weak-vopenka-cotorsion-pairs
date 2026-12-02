import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
variable {C : Type u} [SmallCategory.{u} C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})

attribute [local instance] Types.instFunLike Types.instConcreteCategory

local instance : J.PreservesSheafification (forget AddCommGrp.{u}) :=
  GrothendieckTopology.instPreservesSheafification J _

def generators (c : C) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.val)).obj ((PresheafOfModules.free R.val).obj (yoneda.obj c))

theorem generators_separating : IsSeparating (Set.range (generators J R)) := by
  intro X Y f g hf
  let ad := PresheafOfModules.sheafificationAdjunction (𝟙 R.val)
  apply (SheafOfModules.forget R).map_injective
  apply PresheafOfModules.freeYoneda.isSeparating R.val
  rintro _ ⟨c,rfl⟩ a
  apply (ad.homEquiv _ _).symm.injective
  simpa only [← Adjunction.homEquiv_naturality_right_symm] using hf _ ⟨c,rfl⟩ ((ad.homEquiv _ _).symm a)

theorem sheaf_grothendieck : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  letI : HasColimitsOfSize.{u,u} (SheafOfModules.{u} R) := ⟨fun _ _ => inferInstance⟩
  letI : HasSeparator (SheafOfModules.{u} R) := ⟨⟨_,(generators_separating J R).isSeparator_coproduct⟩⟩
  letI : AB5 (SheafOfModules.{u} R) := ⟨fun K _ _ => by
    letI : HasExactColimitsOfShape K (PresheafOfModules.{u} R.val) :=
      HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf R.val)
    exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.val)).hasExactColimitsOfShape K⟩
  exact {}

end
end Cotorsion.Forcing
