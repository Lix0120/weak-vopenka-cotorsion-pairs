import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'
variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] [HasCokernels C]

/-- The complex concentrated in degree two. -/
@[simps, reducible] noncomputable def lastDegree : C ⥤ ShortComplex C where
  obj Y := ShortComplex.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ Y) (by simp)
  map f := ShortComplex.homMk 0 0 f (by simp) (by simp)
  map_id _ := ShortComplex.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl
  map_comp _ _ := ShortComplex.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl

/-- The cokernel of the differential from degree one to degree two. -/
noncomputable def cokernelFunctor : ShortComplex C ⥤ C where
  obj M := cokernel M.g
  map f := cokernel.map _ _ f.τ₂ f.τ₃ f.comm₂₃.symm
  map_id M := by apply (cancel_epi (cokernel.π M.g)).mp; simp
  map_comp {M N P} f g := by apply (cancel_epi (cokernel.π M.g)).mp; simp

noncomputable def cokernelHomEquiv (M : ShortComplex C) (Y : C) :
    ((cokernelFunctor C).obj M ⟶ Y) ≃ (M ⟶ (lastDegree C).obj Y) where
  toFun f := ShortComplex.homMk 0 0 (cokernel.π M.g ≫ f) (by simp) (by simp)
  invFun f := cokernel.desc M.g f.τ₃ (by simpa using f.comm₂₃.symm)
  left_inv f := (cancel_epi (cokernel.π M.g)).mp (by simp)
  right_inv f := ShortComplex.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by simp)

/-- The adjunction in the proof of Lemma 4.2 before composition with `L ⊣ Γ`. -/
noncomputable def cokernelAdjunction : cokernelFunctor C ⊣ lastDegree C :=
  Adjunction.mkOfHomEquiv {
    homEquiv := cokernelHomEquiv C
    homEquiv_naturality_left_symm := fun {M N Y} f g => by
      apply (cancel_epi (cokernel.π M.g)).mp
      simp [cokernelHomEquiv, cokernelFunctor]
    homEquiv_naturality_right := fun f g => by
      apply ShortComplex.hom_ext
      · apply Subsingleton.elim
      · apply Subsingleton.elim
      · simp [cokernelHomEquiv] }

instance : (lastDegree C).Full where
  map_surjective f := ⟨f.τ₃,
    ShortComplex.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl⟩

instance : (lastDegree C).Faithful where
  map_injective h := congrArg ShortComplex.Hom.τ₃ h

instance : (lastDegree C).PreservesEpimorphisms where
  preserves {X Y} f _ := ⟨fun {Z} a b h => by
    apply ShortComplex.hom_ext
    · apply Subsingleton.elim
    · apply Subsingleton.elim
    · exact (cancel_epi f).mp (congrArg ShortComplex.Hom.τ₃ h)⟩

variable {E : Type u'} [Category.{v'} E]

/-- `F M = L (coker M.g)` and `G Y = (0 ⟶ 0 ⟶ Γ Y)`. -/
noncomputable def transferAdjunction {L : C ⥤ E} {Γ : E ⥤ C} (adj : L ⊣ Γ) :
    cokernelFunctor C ⋙ L ⊣ Γ ⋙ lastDegree C :=
  (cokernelAdjunction C).comp adj

instance transferCounit_isIso {L : C ⥤ E} {Γ : E ⥤ C} (adj : L ⊣ Γ) (Y : E)
    [IsIso (adj.counit.app Y)] : IsIso ((transferAdjunction C adj).counit.app Y) := by
  rw [transferAdjunction, Adjunction.comp_counit_app]
  infer_instance

end Cotorsion
