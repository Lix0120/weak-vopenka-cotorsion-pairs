import WvpCpc.Forcing.DenseSite
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Category.Ring.Limits

namespace Cotorsion.Forcing
open CategoryTheory Opposite
universe u
noncomputable section

def ringOpposite : RingCat.{u} ⥤ RingCat.{u} where
  obj S := RingCat.of Sᵐᵒᵖ
  map f := RingCat.ofHom f.hom.op
  map_id _ := rfl
  map_comp _ _ := rfl

def doubleOpposite : 𝟭 RingCat.{u} ≅ ringOpposite ⋙ ringOpposite :=
  NatIso.ofComponents (fun S => (RingEquiv.opOp S).toRingCatIso) (by intros; rfl)

def ringOppositeEquivalence : RingCat.{u} ≌ RingCat.{u} where
  functor := ringOpposite
  inverse := ringOpposite
  unitIso := doubleOpposite
  counitIso := doubleOpposite.symm
  functor_unitIso_comp _ := by ext x; rfl

def oppositeRing {P : Type u} [SmallCategory P] {J : GrothendieckTopology P}
    (R : Sheaf J RingCat.{u}) : Sheaf J RingCat.{u} := by
  letI : ringOpposite.{u}.IsEquivalence := ringOppositeEquivalence.isEquivalence_functor
  exact (sheafCompose J ringOpposite).obj R

end
end Cotorsion.Forcing
