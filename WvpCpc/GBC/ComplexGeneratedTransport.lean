import WvpCpc.GBC.ComplexZeroMorphisms

namespace Cotorsion.GBC.InternalModule.Complex.Transport
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} {D : Type u'} [cC : Category.{v} C] [cD : Category.{v'} D]
  [aC : Abelian C] [aD : Abelian D]
noncomputable section

private abbrev standard (E : Type*) [Category E] [Abelian E] : HasZeroMorphisms E := inferInstance

theorem cogenerated [zC : HasZeroMorphisms C] [zD : HasZeroMorphisms D] (e : C ≌ D)
    {Q : C → Prop} {Q' A B : D → Prop}
    (image : ∀ Y, Q Y → ∃ Z, Q' Z ∧ Nonempty (e.functor.obj Y ≅ Z))
    (cover : ∀ Z, Q' Z → ∃ Y, Q Y ∧ Nonempty (e.functor.obj Y ≅ Z))
    (left : ∀ X, A X ↔ ∀ Y, Q' Y → @ExtOrth D cD zD X Y)
    (pair : @IsCotorsionPair D cD zD A B) (complete : @IsComplete D cD zD A B) :
    let U := fun X => ∀ Y, Q Y → @ExtOrth C cC zC X Y
    let V := fun Y => ∀ X, U X → @ExtOrth C cC zC X Y
    @IsComplete C cC zC U V := by
  have eq : zC=standard C := Subsingleton.elim _ _
  have eq' : zD=standard D := Subsingleton.elim _ _
  subst zC
  subst zD
  let U := fun X => ∀ Y, Q Y → ExtOrth X Y
  let V := fun Y => ∀ X, U X → ExtOrth X Y
  change IsComplete U V
  have u (X : C) : U X ↔ A (e.functor.obj X) := by
    rw [left]
    constructor
    · intro ux Z qz
      obtain ⟨Y,qy,⟨i⟩⟩ := cover Z qz
      exact ExtOrth.of_iso ((extOrth_iff_map e X Y).1 (ux Y qy)) (Iso.refl _) i
    · intro ax Y qy
      obtain ⟨Z,qz,⟨i⟩⟩ := image Y qy
      exact (extOrth_iff_map e X Y).2 (ExtOrth.of_iso (ax Z qz) (Iso.refl _) i.symm)
  have pb := pair.of_equivalence e
  have v (Y : C) : V Y ↔ B (e.functor.obj Y) := by
    apply Iff.trans _ (pb.right_iff Y).symm
    exact ⟨fun p X x=>p X ((u X).2 x),fun p X x=>p X ((u X).1 x)⟩
  have al : U ∘ e.inverse.obj=A := funext (fun X=>propext ((u _).trans (mem_iso pair (e.counitIso.app X)).1))
  have bl : V ∘ e.inverse.obj=B := funext (fun X=>propext ((v _).trans (mem_iso pair (e.counitIso.app X)).2))
  apply isComplete_of_equivalence e
  rwa [al,bl]

end
end Cotorsion.GBC.InternalModule.Complex.Transport
