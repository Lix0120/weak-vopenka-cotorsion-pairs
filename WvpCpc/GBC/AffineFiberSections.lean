import WvpCpc.GBC.AffineFibers

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (N : NaturalNumbers h)
variable {E K : Fields M} {j q : M}
noncomputable section

private abbrev L := Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S
private abbrev R := twoElementAlgebra N I S
variable (mE : RightModule h (R (I:=I) (S:=S) N).fields E)
variable (seq : ExactSequence h ((R (I:=I) (S:=S) N).fields 0) K E (L (I:=I) (S:=S) gH N).fields j q)

structure FiberFamily (E : Fields M) (q z : M) : Prop where
  func : IsFunction r (smallSubsets h H I) (E 0) z
  mem : ∀ U, r U (smallSubsets h H I) → r (h.value z U) (D.fiber gH N E q U)
  restrict : ∀ U, r U (smallSubsets h H I) → ∀ V, r V (smallSubsets h H I) → SubsetOf r U V →
    restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) (h.value z V)=h.value z U

include sub mE seq in
/-- A section of q is equivalent to a compatible family of lifts over the inclusions. -/
theorem section_iff_fiberFamily :
    (∃ f, Linear h ((R (I:=I) (S:=S) N).fields 0) (L (I:=I) (S:=S) gH N).fields E f ∧
      ∀ x, r x ((L (I:=I) (S:=S) gH N).fields 0) → h.value q (h.value f x)=x) ↔
    ∃ z, D.FiberFamily gH N E q z := by
  let G := Presheaf.injections (h:=h) H gH
  let A := D.stage_presentation sub gH
  let k := TwoElementRing.coefficients N
  let L' := L (I:=I) (S:=S) gH N
  let R' := R (I:=I) (S:=S) N
  have mL := L'.module R'
  constructor
  · rintro ⟨f,lf,over⟩
    let z := A.evalHom k f
    have vals := A.section_of_hom k L' R' mE lf
    have c := (D.compatibleModule_iff sub gH N).2 vals
    refine ⟨z,c.1,fun U hu => (D.mem_fiber gH N).2 ⟨h.value_mem c.1 hu,c.2.1 U hu,?_⟩,c.2.2⟩
    have ev : h.value z U = h.value f (D.inclusionDelta gH N U) :=
      (A.evalHom_value k hu).trans (congrArg (h.value f) (D.inclusionDelta_eq sub gH N hu))
    exact (congrArg (h.value q) ev).trans (over _ (D.inclusionDelta_mem sub gH N hu))
  · rintro ⟨z,Z⟩
    have valU (U : M) (hu : r U (smallSubsets h H I)) := (D.mem_fiber gH N).1 (Z.mem _ hu)
    have c : D.CompatibleModule (X:=E) N z := ⟨Z.func,fun U hu => (valU U hu).2.1,Z.restrict⟩
    obtain ⟨f,⟨lf,ev⟩,_⟩ := D.existsUnique_from_compatible sub gH N mE c
    have lf' := Linear.compose h mL lf seq.right
    have lid := Linear.identity h L'.fields mL
    have eq : A.evalHom k (h.compose f q)=A.evalHom k (h.identity (L'.fields 0)) := by
      apply h.function_ext (A.section_of_hom k L' R' mL lf').func (A.section_of_hom k L' R' mL lid).func
      intro U hu
      rw [A.evalHom_value k hu,A.evalHom_value k hu]
      change h.value (h.compose f q) ((G.pointed I S).elem k (D.inclusionKey U)) =
        h.value (h.identity (L'.fields 0)) ((G.pointed I S).elem k (D.inclusionKey U))
      rw [D.inclusionDelta_eq sub gH N hu,h.compose_value lf.func (D.inclusionDelta_mem sub gH N hu),
        h.identity_value (D.inclusionDelta_mem sub gH N hu)]
      exact (congrArg (h.value q) (ev U hu)).trans (valU U hu).2.2
    have same := A.eq_of_evaluation N L' R' mL lf' lid eq
    exact ⟨f,lf,fun x hx => (h.compose_value lf.func hx).symm.trans ((congrArg (fun u => h.value u x) same).trans (h.identity_value hx))⟩

include sub mE seq in
/-- By (1), the section given by a compatible family is unique. -/
theorem unique_section_iff_fiberFamily (mK : RightModule h (R (I:=I) (S:=S) N).fields K)
    (zero : ∀ t, Linear h ((R (I:=I) (S:=S) N).fields 0) (L (I:=I) (S:=S) gH N).fields K t →
      ∀ x, r x ((L (I:=I) (S:=S) gH N).fields 0) → h.value t x=K 1) :
    (∃! f, Linear h ((R (I:=I) (S:=S) N).fields 0) (L (I:=I) (S:=S) gH N).fields E f ∧
      ∀ x, r x ((L (I:=I) (S:=S) gH N).fields 0) → h.value q (h.value f x)=x) ↔
    ∃ z, D.FiberFamily gH N E q z := by
  obtain ⟨toF,fromF⟩ := D.section_iff_fiberFamily sub gH N mE seq
  refine ⟨fun un => toF un.exists,fun z => ?_⟩
  obtain ⟨f,lf,rf⟩ := fromF z
  refine ⟨f,⟨lf,rf⟩,?_⟩
  rintro g ⟨lg,rg⟩
  have mL := (L (I:=I) (S:=S) gH N).module (R (I:=I) (S:=S) N)
  exact h.function_ext lg.func lf.func (seq.equal_lifts mL mK mE mL lg lf (fun x hx => (rg x hx).trans (rf x hx).symm) zero)

end
end Cotorsion.GBC.BoundedGraph.Charts
