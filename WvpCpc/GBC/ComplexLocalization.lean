import WvpCpc.GBC.ComplexValidCodes
import WvpCpc.GBC.ComplexEnvelope
import WvpCpc.Transfer

namespace Cotorsion.GBC.MaterialModuleCat
open InternalModule CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

private def lastCode (Z : MaterialModuleCat h R) (z : M) := h.tupleCode ![code h Z.fields,code h Z.fields,z,
  (0 : Z ⟶ Z).1,constantMap h (Z.fields 0) (readFields h z 1)]

private theorem lastCode_class (Z : MaterialModuleCat h R) : h.ClassMap (lastCode Z) := by
  apply h.classMap_tupleCode
  intro i
  fin_cases i
  · exact h.classMap_const _
  · exact h.classMap_const _
  · exact h.classMap_id
  · exact h.classMap_const _
  · exact CoherentEnd.constantMap_class (h.classMap_const _) (readFields_class h 1)

private theorem lastCode_value [HasZeroObject (MaterialModuleCat h R)] (Y : MaterialModuleCat h R) :
    lastCode (0 : MaterialModuleCat h R) (code h Y.fields)=Complex.codeOf (Complex.ofMaterial ((lastDegree _).obj Y)) := by
  simp only [lastCode,readFields_code]
  rfl

variable {D : Type v} [Category.{w} D] [Abelian D]
  {L : MaterialModuleCat h R ⥤ D} {Γ : D ⥤ MaterialModuleCat h R}
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

omit [Abelian D] in
/-- The image of the right class under the functor's class map on objects. -/
theorem image_admitted_of_codes {B : D → Prop} (ob : D → M) (b : {z | ∃ Y, B Y ∧ ob Y=z}∈classes)
    {g : M → M} (cg : h.ClassMap g) (agree : ∀ Y, B Y → g (ob Y)=code h (Γ.obj Y).fields) :
    {z | ∃ Y, B Y ∧ code h (Γ.obj Y).fields=z}∈classes := by
  convert cg.image_admitted b using 1
  ext z
  constructor
  · rintro ⟨Y,by',rfl⟩
    exact ⟨ob Y,⟨Y,by',rfl⟩,agree Y by'⟩
  · rintro ⟨_,⟨Y,by',rfl⟩,rfl⟩
    exact ⟨Y,by',(agree Y by').symm⟩

/-- Lemma 4.2. Assume CPC in the model. In the exact localization, suppose the codes of Γ(B) for B in the right class
form a class of the model and Γ preserves epimorphisms with kernel in the right class. Then the pair is complete. -/
theorem lemma_4_2 (A : RingAxioms h R) (cpc : SatisfiesCPC r classes)
    (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)] {U V : D → Prop} (pair : IsCotorsionPair U V)
    (classΓ : {z | ∃ Y, V Y ∧ code h (Γ.obj Y).fields=z}∈classes)
    (epiΓ : ∀ {B Z Y : D}, V B → ∀ (i : B ⟶ Z) (p : Z ⟶ Y) (w : i ≫ p=0),
      (ShortComplex.mk i p w).ShortExact → Epi (Γ.map p)) : IsComplete U V := by
  letI := abelian A
  letI := abelian (TriangularRing.ring_axioms A)
  letI := adj.isLeftAdjoint
  letI := enoughInjectives_of_localization adj (exists_essential_injective A)
  apply Cotorsion.complete_of_precovers pair
  apply precover_of_complete_lastDegree adj pair epiΓ
  let S := {z | ∃ Y, V Y ∧ code h (Γ.obj Y).fields=z}
  let T := lastCode (0 : MaterialModuleCat h R) '' S
  have ct : T∈classes := (lastCode_class (0 : MaterialModuleCat h R)).image_admitted classΓ
  have cq : Complex.codedClass (h:=h) (R:=R) T=(fun K=>∃ Y, V Y ∧ K=(Γ ⋙ lastDegree _).obj Y) := by
    funext K
    apply propext
    constructor
    · rintro ⟨_,⟨Y,vy,rfl⟩,e⟩
      have eq := Complex.codeOf_injective ((lastCode_value (Γ.obj Y)).symm.trans e)
      exact ⟨Y,vy,(congrArg Complex.material eq).symm⟩
    · rintro ⟨Y,vy,rfl⟩
      exact ⟨_,⟨Y,vy,rfl⟩,lastCode_value (Γ.obj Y)⟩
  rw [← cq]
  exact Complex.complete_cogenerated_of_cpc A cpc ct

/-- Lemma 4.2 when the object map of the right adjoint on the right class is a class map of the model. -/
theorem lemma_4_2_of_classMap (A : RingAxioms h R) (cpc : SatisfiesCPC r classes)
    (adj : L ⊣ Γ) [∀ Y, IsIso (adj.counit.app Y)] {U V : D → Prop} (pair : IsCotorsionPair U V)
    (ob : D → M) (v : {z | ∃ Y, V Y ∧ ob Y=z}∈classes)
    {g : M → M} (cg : h.ClassMap g) (agree : ∀ Y, V Y → g (ob Y)=code h (Γ.obj Y).fields)
    (epiΓ : ∀ {B Z Y : D}, V B → ∀ (i : B ⟶ Z) (p : Z ⟶ Y) (w : i ≫ p=0),
      (ShortComplex.mk i p w).ShortExact → Epi (Γ.map p)) : IsComplete U V :=
  lemma_4_2 A cpc adj pair (image_admitted_of_codes ob v cg agree) epiΓ

end
end Cotorsion.GBC.MaterialModuleCat
