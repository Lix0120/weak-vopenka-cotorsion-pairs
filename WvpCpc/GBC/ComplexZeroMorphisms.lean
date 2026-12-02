import WvpCpc.Transfer.Equivalence

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
noncomputable section
namespace Transport
variable {C : Type u} {D : Type u'} [cC : Category.{v} C] [cD : Category.{v'} D] [aC : Abelian C] [aD : Abelian D]

private abbrev standardZero (C : Type*) [Category C] [Abelian C] : HasZeroMorphisms C := inferInstance

def shortAbelian (C : Type*) [cC : Category C] [aC : Abelian C] (z : HasZeroMorphisms C) : Abelian (@ShortComplex C cC z) := by
  have e : z=standardZero C := Subsingleton.elim _ _
  subst z
  infer_instance

theorem mem_iso [z : HasZeroMorphisms C] {A B : C → Prop} (p : @IsCotorsionPair C cC z A B) {X Y : C} (e : X ≅ Y) :
    (A X ↔ A Y) ∧ (B X ↔ B Y) := by
  have eq : z=standardZero C := Subsingleton.elim _ _
  subst z
  have left {U V : C} (g : U ≅ V) (hu : A U) : A V := (p.left_iff V).2 (fun Z hz => ExtOrth.of_iso ((p.left_iff U).1 hu Z hz) g (Iso.refl Z))
  have right {U V : C} (g : U ≅ V) (hu : B U) : B V := (p.right_iff V).2 (fun Z hz => ExtOrth.of_iso ((p.right_iff U).1 hu Z hz) (Iso.refl Z) g)
  exact ⟨⟨left e,left e.symm⟩,⟨right e,right e.symm⟩⟩

theorem pair [zC : HasZeroMorphisms C] [zD : HasZeroMorphisms D] {A B : D → Prop} (e : C ≌ D) (p : @IsCotorsionPair D cD zD A B) :
    @IsCotorsionPair C cC zC (A ∘ e.functor.obj) (B ∘ e.functor.obj) := by
  have eq : zC=standardZero C := Subsingleton.elim _ _
  have eq' : zD=standardZero D := Subsingleton.elim _ _
  subst zC
  subst zD
  exact p.of_equivalence e

theorem complete [zC : HasZeroMorphisms C] [zD : HasZeroMorphisms D] {A B : C → Prop} (e : C ≌ D)
    (p : @IsComplete D cD zD (A ∘ e.inverse.obj) (B ∘ e.inverse.obj)) : @IsComplete C cC zC A B := by
  have eq : zC=standardZero C := Subsingleton.elim _ _
  have eq' : zD=standardZero D := Subsingleton.elim _ _
  subst zC
  subst zD
  exact isComplete_of_equivalence e p

end Transport
end
end Cotorsion.GBC.InternalModule.Complex
