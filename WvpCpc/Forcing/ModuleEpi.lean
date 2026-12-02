import WvpCpc.Forcing.Grothendieck
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits Opposite
universe u
noncomputable section
variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
attribute [local instance] Types.instFunLike Types.instConcreteCategory
local instance : J.PreservesSheafification (forget AddCommGrp.{u}) :=
  GrothendieckTopology.instPreservesSheafification J _

theorem toSheaf_preservesColimitsOfShape (K : Type*) [Category K] [HasColimitsOfShape K (PresheafOfModules.{u} R.val)]
    [PreservesColimitsOfShape K (PresheafOfModules.toPresheaf.{u} R.val)] :
    PreservesColimitsOfShape K (SheafOfModules.toSheaf.{u} R) := by
  constructor
  intro D
  let D₀ := D ⋙ SheafOfModules.forget R
  let L := PresheafOfModules.sheafification (𝟙 R.val)
  let G := SheafOfModules.toSheaf.{u} R
  letI : PreservesColimit D₀ (L ⋙ G) :=
    inferInstanceAs (PreservesColimit D₀ (PresheafOfModules.toPresheaf R.val ⋙ presheafToSheaf J AddCommGrp))
  letI : PreservesColimit (D₀ ⋙ L) G :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L (colimit.isColimit D₀))
      (isColimitOfPreserves (L ⋙ G) (colimit.isColimit D₀))
  let e : D₀ ⋙ L ≅ D := isoWhiskerLeft D (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.val)).counit)
  exact preservesColimit_of_iso_diagram G e

theorem toSheaf_epi {M N : SheafOfModules.{u} R} (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf R).map f) := by
  letI : PreservesColimitsOfShape WalkingSpan (SheafOfModules.toSheaf.{u} R) :=
    toSheaf_preservesColimitsOfShape J R WalkingSpan
  infer_instance

theorem locally_surjective_of_epi {M N : Sheaf J AddCommGrp.{u}} (g : M ⟶ N) (he : Epi g) :
    Sheaf.IsLocallySurjective g :=
  (Sheaf.isLocallySurjective_iff_epi' (J := J) AddCommGrp.{u} (F := M) (G := N) g).2 he

theorem locally_surjective {M N : SheafOfModules.{u} R} (f : M ⟶ N) [Epi f] :
    Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map f) :=
  locally_surjective_of_epi J (M := (SheafOfModules.toSheaf R).obj M) (N := (SheafOfModules.toSheaf R).obj N)
    ((SheafOfModules.toSheaf R).map f) (toSheaf_epi J R f)

end
end Cotorsion.Forcing
