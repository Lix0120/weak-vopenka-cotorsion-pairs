import WvpCpc.Transfer.Adjunction
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Abelian

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace Transfer
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : ShortComplex C) {Z : C} (h : K.X₃ ⟶ Z) (w : K.g ≫ h = 0)

/-- The bottom row `K¹ ⟶ K² ⟶ Z` of the diagram in Lemma 4.2. -/
def V : ShortComplex C := ShortComplex.mk K.g h w

/-- The top row of the diagram, with terms `Kʲ ⊞ Vʲ`. -/
noncomputable def E : ShortComplex C :=
  ShortComplex.mk
    (biprod.lift (biprod.desc K.f (-𝟙 K.X₂)) (biprod.snd ≫ K.g))
    (biprod.desc K.g (𝟙 _) ≫ biprod.lift (𝟙 K.X₃) h) (by
      rw [← assoc]
      suffices biprod.lift (biprod.desc K.f (-𝟙 K.X₂)) (biprod.snd ≫ K.g) ≫
          biprod.desc K.g (𝟙 K.X₃) = 0 by rw [this, zero_comp]
      apply biprod.hom_ext' <;> simp [biprod.lift_desc, comp_add])

/-- The inclusion of the first summands. -/
noncomputable def inclusion : K ⟶ E K h :=
  ShortComplex.homMk biprod.inl biprod.inl biprod.inl
    (by apply biprod.hom_ext <;> simp [E])
    (by apply biprod.hom_ext <;> simp [E, w])

/-- The projection onto the second summands. -/
noncomputable def projection : E K h ⟶ V K h w :=
  ShortComplex.homMk biprod.snd biprod.snd biprod.snd (by simp [E, V])
    (by apply biprod.hom_ext' <;> simp [E, V, w])

noncomputable def extension : ShortComplex (ShortComplex C) :=
  ShortComplex.mk (inclusion K h w) (projection K h w)
    (by apply ShortComplex.hom_ext <;> simp [inclusion, projection])

/-- All three sequences in the diagram are split exact in each degree. -/
theorem degreewise_shortExact :
    ((extension K h w).map ShortComplex.π₁).ShortExact ∧
    ((extension K h w).map ShortComplex.π₂).ShortExact ∧
    ((extension K h w).map ShortComplex.π₃).ShortExact :=
  ⟨(ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact,
    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact,
    (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact⟩

/-- The isomorphism `coker d¹_E ≅ Z` is given by `(u,z) ↦ h(u) - z`. -/
noncomputable def cokernelEIso : cokernel (E K h).g ≅ Z where
  hom := cokernel.desc _ (biprod.desc h (-𝟙 Z)) (by simp [E, assoc])
  inv := -biprod.inr ≫ cokernel.π _
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (E K h).g)).mp
    rw [cokernel.π_desc_assoc, comp_id]
    apply biprod.hom_ext'
    · have zeroGraph : biprod.lift (𝟙 K.X₃) h ≫ cokernel.π (E K h).g = 0 := by
        have hz := congrArg (fun f => biprod.inr ≫ f) (cokernel.condition (E K h).g)
        simpa only [E, comp_zero, biprod.inr_desc, biprod.inr_desc_assoc, id_comp, ← assoc biprod.inr] using hz
      rw [biprod.lift_eq, id_comp, add_comp, assoc, add_eq_zero_iff_eq_neg] at zeroGraph
      simpa using zeroGraph.symm
    · simp
  inv_hom_id := by simp [neg_comp]

@[reassoc (attr := simp)]
theorem cokernelEIso_π_hom : cokernel.π (E K h).g ≫ (cokernelEIso K h).hom =
    biprod.desc h (-𝟙 Z) := cokernel.π_desc _ _ _

/-- On the cokernel, the inclusion in degree two induces `h`. -/
theorem cokernel_inclusion :
    cokernel.π K.g ≫ (cokernelFunctor C).map (inclusion K h w) ≫ (cokernelEIso K h).hom = h := by
  simp [cokernelFunctor, inclusion]

end Transfer
end Cotorsion
