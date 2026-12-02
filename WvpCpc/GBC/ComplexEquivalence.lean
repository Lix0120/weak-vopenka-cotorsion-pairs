import WvpCpc.GBC.ComplexSplit
import WvpCpc.GBC.ComplexCategory

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

theorem Pieces.nonempty_totalIso (A : RingAxioms h R) (X : MaterialModuleCat h (TriangularRing.fields (h:=h) R)) :
    Nonempty ((totalFunctor A).obj (Pieces.complex A X.module) ≅ X) := by
  let K := Pieces.complex A X.module
  obtain ⟨s,t,ls,lt,ts,st⟩ := Pieces.exists_total_iso A X.module
  let F : (totalFunctor A).obj K ⟶ X := ⟨t,mem_homs.2 lt⟩
  let G : X ⟶ (totalFunctor A).obj K := ⟨s,mem_homs.2 ls⟩
  exact ⟨⟨F,G,MaterialModuleCat.hom_ext (fun x mx=>(h.compose_value lt.func mx).trans ((st x mx).trans (h.identity_value mx).symm)),
    MaterialModuleCat.hom_ext (fun x mx=>(h.compose_value ls.func mx).trans ((ts x mx).trans (h.identity_value mx).symm))⟩⟩

instance (A : RingAxioms h R) : (totalFunctor A).EssSurj where
  mem_essImage X := ⟨_,Pieces.nonempty_totalIso A X⟩
instance (A : RingAxioms h R) : (totalFunctor A).IsEquivalence where

/-- The total module of a material three-term complex. -/
def equivalence (A : RingAxioms h R) : Complex h R ≌ MaterialModuleCat h (TriangularRing.fields (h:=h) R) := (totalFunctor A).asEquivalence

/-- The triangular equivalence in Lemma 4.2 for the category of material right modules. -/
def shortComplexEquivalence (A : RingAxioms h R) : ShortComplex (MaterialModuleCat h R) ≌ MaterialModuleCat h (TriangularRing.fields (h:=h) R) :=
  ((materialFunctor h R).asEquivalence).symm.trans (equivalence A)

end
end Cotorsion.GBC.InternalModule.Complex
