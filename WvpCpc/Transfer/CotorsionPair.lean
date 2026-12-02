import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Adjunction.Limits

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v u' v' r m

section Definitions

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- `A ⊥ B` if every extension of `A` by `B` splits. -/
def ExtOrth (A B : C) : Prop :=
  ∀ {Z : C} (j : B ⟶ Z) (p : Z ⟶ A) (w : j ≫ p = 0),
    (ShortComplex.mk j p w).ShortExact → ∃ s : A ⟶ Z, s ≫ p = 𝟙 A

/-- A cotorsion pair of object classes. -/
structure IsCotorsionPair (A B : C → Prop) : Prop where
  left_iff : ∀ X, A X ↔ ∀ Y, B Y → ExtOrth X Y
  right_iff : ∀ Y, B Y ↔ ∀ X, A X → ExtOrth X Y

/-- The two short exact sequences for each object in a complete cotorsion pair. -/
def IsComplete (A B : C → Prop) : Prop :=
  ∀ X : C,
    (∃ (K P : C) (j : K ⟶ P) (p : P ⟶ X) (w : j ≫ p = 0),
      B K ∧ A P ∧ (ShortComplex.mk j p w).ShortExact) ∧
    (∃ (Y Q : C) (j : X ⟶ Y) (p : Y ⟶ Q) (w : j ≫ p = 0),
      B Y ∧ A Q ∧ (ShortComplex.mk j p w).ShortExact)

/-- The cotorsion pair generated on the left by right orthogonality to an object class. -/
theorem leftOrthogonal_pair (D : C → Prop) :
    let A := fun X => ∀ Y, D Y → ExtOrth X Y
    let B := fun Y => ∀ X, A X → ExtOrth X Y
    IsCotorsionPair A B := by
  dsimp
  exact ⟨fun X => ⟨fun h Y hY => hY X h, fun h Y hY => h Y (fun Z hZ => hZ Y hY)⟩,
    fun _ => Iff.rfl⟩

end Definitions

/-- Universe-bounded CPC for rings in `Type r` and right modules in `Type m`. -/
def CPC : Prop :=
  ∀ (R : Type r) [Ring R] (A B : ModuleCat.{m} Rᵐᵒᵖ → Prop),
    IsCotorsionPair A B → IsComplete A B

section Lifting

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A pullback of a short exact sequence is short exact. -/
theorem pullback_shortExact {A B E Y : C} (j : B ⟶ E) (p : E ⟶ Y) (w : j ≫ p = 0)
    (h : (ShortComplex.mk j p w).ShortExact) (a : A ⟶ Y) :
    ∃ (j' : B ⟶ pullback p a) (w' : j' ≫ pullback.snd p a = 0),
      (ShortComplex.mk j' (pullback.snd p a) w').ShortExact := by
  letI : Epi p := h.epi_g
  letI : Mono j := h.mono_f
  let j' : B ⟶ pullback p a := pullback.lift j 0 (by simp [w])
  let p' := pullback.snd p a
  have w' : j' ≫ p' = 0 := by simp [j', p']
  haveI : Mono j' := mono_of_mono_fac (show j' ≫ pullback.fst p a = j by simp [j'])
  have hk : IsLimit (KernelFork.ofι j' w') := KernelFork.IsLimit.ofι' j' w' (fun k hk => by
    have hz : (k ≫ pullback.fst p a) ≫ p = 0 := by
      rw [assoc, pullback.condition, ← assoc]
      change (k ≫ p') ≫ a = 0
      rw [hk, zero_comp]
    let l := h.exact.lift (k ≫ pullback.fst p a) hz
    refine ⟨l, pullback.hom_ext ?_ ?_⟩
    · simpa [j', l] using h.exact.lift_f (k ≫ pullback.fst p a) hz
    · simpa [j', p'] using hk.symm )
  let S := ShortComplex.mk j' p' w'
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hk)
    (inferInstanceAs (Mono j')) (inferInstanceAs (Epi (pullback.snd p a)))
  exact ⟨j', w', hS⟩

/-- If `A ⊥ B`, a pullback of an extension of `Y` by `B` along `a : A ⟶ Y` gives a lift of `a`. -/
theorem ExtOrth.lift {A B E Y : C} (hAB : ExtOrth A B)
    (j : B ⟶ E) (p : E ⟶ Y) (w : j ≫ p = 0)
    (h : (ShortComplex.mk j p w).ShortExact) (a : A ⟶ Y) :
    ∃ b : A ⟶ E, b ≫ p = a := by
  obtain ⟨j', w', hS⟩ := pullback_shortExact j p w h a
  let p' := pullback.snd p a
  obtain ⟨s, hs⟩ := hAB j' p' w' hS
  refine ⟨s ≫ pullback.fst p a, ?_⟩
  rw [assoc, pullback.condition, ← assoc]
  change (s ≫ p') ≫ a = a
  rw [hs, id_comp]

/-- If `P ⊥ GB` and `G` preserves epimorphisms with kernel `B`, then `FP ⊥ B`. -/
theorem extOrth_of_adjunction {E : Type u'} [Category.{v'} E] [Abelian E]
    {F : C ⥤ E} {G : E ⥤ C} (adj : F ⊣ G) (P : C) (B : E)
    (hPB : ExtOrth P (G.obj B))
    (hG : ∀ {Z Y : E} (j : B ⟶ Z) (p : Z ⟶ Y) (w : j ≫ p = 0),
      (ShortComplex.mk j p w).ShortExact → Epi (G.map p)) :
    ExtOrth (F.obj P) B := by
  intro Z j p w h
  letI := adj.isRightAdjoint
  letI : Mono j := h.mono_f
  letI : Epi (G.map p) := hG j p w h
  let S := ShortComplex.mk j p w
  have hS : (S.map G).ShortExact := ShortComplex.ShortExact.mk'
    (h.exact.map_of_mono_of_preservesKernel G h.mono_f inferInstance)
    (inferInstanceAs (Mono (G.map j))) (inferInstanceAs (Epi (G.map p)))
  obtain ⟨l, hl⟩ := hPB.lift (G.map j) (G.map p) (S.map G).zero hS
    (adj.homEquiv P (F.obj P) (𝟙 _))
  refine ⟨(adj.homEquiv P Z).symm l, ?_⟩
  apply (adj.homEquiv P _).injective
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hl]

end Lifting
end Cotorsion
