import WvpCpc.GBC.GrothendieckHomClasses

namespace Cotorsion.GBC.PreadditiveCoding
open CategoryTheory CategoryTheory.Limits InternalModule MaterialModuleCat
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D : Type v} [Category.{w} D] [Abelian D] (C : PreadditiveCoding h D)
noncomputable section

/-- If U is in the left class, Hom(U,-) preserves epimorphisms with kernel in the right class. -/
theorem epi_of_shortExact {A B : D → Prop} (pair : IsCotorsionPair A B) {U K Z Y : D} (mU : A U) (mK : B K)
    (i : K ⟶ Z) (p : Z ⟶ Y) (w : i ≫ p=0) (seq : (ShortComplex.mk i p w).ShortExact) : Epi ((C.coyoneda U).map p) := by
  apply epi_of_surjective
  refine ⟨(linear _).func,?_⟩
  intro y my
  obtain ⟨f,rfl⟩ := C.mem_hom.1 my
  obtain ⟨g,eg⟩ := ExtOrth.lift ((pair.left_iff U).1 mU K mK) i p w seq f
  exact ⟨C.val g,(C.hom U Z g).2,(C.map_value g p).trans (congrArg C.val eg)⟩

theorem complete_of_gabrielPopescu (cpc : SatisfiesCPC r classes) {A B : D → Prop} (pair : IsCotorsionPair A B)
    (admitted : {z | ∃ Y, B Y ∧ C.object Y=z}∈classes) {U : D} (mU : A U)
    {L : MaterialModuleCat h (C.endRing U) ⥤ D} [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (adj : L ⊣ C.coyoneda U) [∀ X, IsIso (adj.counit.app X)] : IsComplete A B :=
  MaterialModuleCat.lemma_4_2_of_classMap (C.endRing_axioms U) cpc adj pair C.object admitted
    (C.homModule_class (h.classMap_const (C.object U)) h.classMap_id) (fun _ _=>rfl) (C.epi_of_shortExact pair mU)

end
end Cotorsion.GBC.PreadditiveCoding
