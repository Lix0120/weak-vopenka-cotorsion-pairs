import WvpCpc.GBC.ComplexMaterialCPC
import WvpCpc.GBC.ComplexClassCodes
import WvpCpc.GBC.ComplexZeroMorphisms

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R)
local notation "T" => TriangularRing.fields (h:=h) R

def codedClass (D : Set M) (K : ShortComplex (MaterialModuleCat h R)) := codeOf (ofMaterial K) ∈ D

def inverseIso (X : MaterialModuleCat h T) : (Pieces.complex A X.module).material ≅ (shortComplexEquivalence A).inverse.obj X := by
  let e := equivalence A
  let K := Pieces.complex A X.module
  let a := (Pieces.nonempty_totalIso A X).some
  let b : K ≅ e.inverse.obj X := e.unitIso.app K ≪≫ e.inverse.mapIso a
  exact (materialFunctor h R).mapIso b

variable [ar : Abelian (MaterialModuleCat h R)] [atg : Abelian (MaterialModuleCat h (TriangularRing.fields (h:=h) R))]
variable (C : Fin 2 → Set M) (pair : IsCotorsionPair (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)))

omit atg in
include ar pair in
private theorem iso_mem {X Y : ShortComplex (MaterialModuleCat h R)} (e : X ≅ Y) (i : Fin 2) : codedClass (C i) X ↔ codedClass (C i) Y := by
  letI : Abelian (ShortComplex (MaterialModuleCat h R)) := Transport.shortAbelian _ _
  have m := Transport.mem_iso pair e
  fin_cases i
  · exact m.1
  · exact m.2

include ar atg A pair in
/-- CPC gives both material approximation sequences for each class-coded cotorsion pair of three-term complexes. -/
theorem complete_shortComplex_of_cpc (cpc : SatisfiesCPC r classes) (hc : ∀ i, C i∈classes) :
    IsComplete (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)) := by
  letI : Abelian (ShortComplex (MaterialModuleCat h R)) := Transport.shortAbelian _ _
  let e := shortComplexEquivalence A
  let D (i : Fin 2) := Pieces.classOf A (C i)
  have eq (i : Fin 2) : codedClass (h:=h) (R:=R) (C i) ∘ e.inverse.obj=MaterialModuleCat.codedClass (h:=h) (R:=T) (D i) := by
    funext X
    apply propext
    exact (iso_mem C pair (inverseIso A X) i).symm.trans (Pieces.mem_classOf A X.fields).symm
  have pp := Transport.pair e.symm pair
  change IsCotorsionPair (codedClass (C 0) ∘ e.inverse.obj) (codedClass (C 1) ∘ e.inverse.obj) at pp
  rw [eq 0,eq 1] at pp
  apply Transport.complete e
  rw [eq 0,eq 1]
  exact MaterialModuleCat.complete_of_cpc (TriangularRing.ring_axioms A) D cpc (fun i=>Pieces.classOf_mem A (hc i)) pp

end
end Cotorsion.GBC.InternalModule.Complex
