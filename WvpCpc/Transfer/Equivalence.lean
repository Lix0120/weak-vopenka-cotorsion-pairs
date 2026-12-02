import WvpCpc.Transfer.Orthogonal
import WvpCpc.Transfer.Degreewise
import WvpCpc.Triangular.Equivalence

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v u' v' r m
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

private theorem extOrth_of_image (e : C ≌ D) {X Y : C}
    (h : ExtOrth (e.functor.obj X) (e.functor.obj Y)) : ExtOrth X Y := by
  intro Z j p w hs
  let S := ShortComplex.mk j p w
  let T := S.map e.functor
  obtain ⟨s, hsp⟩ := h T.f T.g T.zero (hs.map_of_exact e.functor)
  refine ⟨e.functor.preimage s, e.functor.map_injective ?_⟩
  simpa using hsp

theorem extOrth_iff_map (e : C ≌ D) (X Y : C) :
    ExtOrth X Y ↔ ExtOrth (e.functor.obj X) (e.functor.obj Y) :=
  ⟨fun h => extOrth_of_image e.symm (ExtOrth.of_iso h (e.unitIso.app X) (e.unitIso.app Y)),
    extOrth_of_image e⟩

private theorem left_of_iso {A B : C → Prop} (h : IsCotorsionPair A B) {X Y : C}
    (e : X ≅ Y) (hx : A X) : A Y :=
  (h.left_iff Y).mpr (fun Z hZ => ExtOrth.of_iso ((h.left_iff X).mp hx Z hZ) e (Iso.refl Z))

private theorem right_of_iso {A B : C → Prop} (h : IsCotorsionPair A B) {X Y : C}
    (e : X ≅ Y) (hx : B X) : B Y :=
  (h.right_iff Y).mpr (fun Z hZ => ExtOrth.of_iso ((h.right_iff X).mp hx Z hZ) (Iso.refl Z) e)

theorem IsCotorsionPair.of_equivalence {A B : D → Prop} (h : IsCotorsionPair A B) (e : C ≌ D) :
    IsCotorsionPair (A ∘ e.functor.obj) (B ∘ e.functor.obj) where
  left_iff X := by
    constructor
    · intro hx Y hy
      exact (extOrth_iff_map e X Y).mpr ((h.left_iff _).mp hx _ hy)
    · intro hX
      apply (h.left_iff _).mpr
      intro Y hY
      let i := e.counitIso.app Y
      intro Z j p w hs
      exact ExtOrth.of_iso ((extOrth_iff_map e X (e.inverse.obj Y)).mp
        (hX (e.inverse.obj Y) (right_of_iso h i.symm hY))) (Iso.refl _) i j p w hs
  right_iff Y := by
    constructor
    · intro hy X hx
      exact (extOrth_iff_map e X Y).mpr ((h.right_iff _).mp hy _ hx)
    · intro hY
      apply (h.right_iff _).mpr
      intro X hX
      let i := e.counitIso.app X
      intro Z j p w hs
      exact ExtOrth.of_iso ((extOrth_iff_map e (e.inverse.obj X) Y).mp
        (hY (e.inverse.obj X) (left_of_iso h i.symm hX))) i (Iso.refl _) j p w hs

private theorem shortExact_ends (S : ShortComplex C) (hS : S.ShortExact) {X Z : C}
    (a : X ≅ S.X₁) (b : S.X₃ ≅ Z) :
    ∃ w, (ShortComplex.mk (a.hom ≫ S.f) (S.g ≫ b.hom) w).ShortExact := by
  have w : (a.hom ≫ S.f) ≫ S.g ≫ b.hom = 0 := by simp
  let T := ShortComplex.mk _ _ w
  let iso : T ≅ S := ShortComplex.isoMk a (Iso.refl _) b.symm (by simp [T]) (by simp [T])
  exact ⟨w, ShortComplex.shortExact_of_iso iso.symm hS⟩

theorem isComplete_of_equivalence (e : C ≌ D) {A B : C → Prop}
    (h : IsComplete (A ∘ e.inverse.obj) (B ∘ e.inverse.obj)) : IsComplete A B := by
  intro X
  obtain ⟨h₁,h₂⟩ := h (e.functor.obj X)
  constructor
  · obtain ⟨K,P,j,p,w,hK,hP,hS⟩ := h₁
    let S := (ShortComplex.mk j p w).map e.inverse
    obtain ⟨w',h'⟩ := shortExact_ends S (hS.map_of_exact _) (Iso.refl _) (e.unitIso.app X).symm
    exact ⟨S.X₁, S.X₂, _, _, w', hK, hP, h'⟩
  · obtain ⟨Y,Q,j,p,w,hY,hQ,hS⟩ := h₂
    let S := (ShortComplex.mk j p w).map e.inverse
    obtain ⟨w',h'⟩ := shortExact_ends S (hS.map_of_exact _) (e.unitIso.app X) (Iso.refl _)
    exact ⟨S.X₂, S.X₃, _, _, w', hY, hQ, h'⟩

/-- CPC for three-term complexes via the triangular matrix quotient. -/
theorem complete_shortComplex_of_cpc (h : CPC.{r,m}) (R : Type r) [Ring R]
    (A B : ShortComplex (ModuleCat.{m} Rᵐᵒᵖ) → Prop) (hAB : IsCotorsionPair A B) :
    IsComplete A B := by
  let e := Triangular.complexEquivalence.{r,m} R
  exact isComplete_of_equivalence e (h (Triangular R) _ _ (hAB.of_equivalence e.symm))

end Cotorsion
