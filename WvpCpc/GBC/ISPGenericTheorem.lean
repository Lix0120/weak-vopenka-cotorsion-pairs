import WvpCpc.GBC.ISPBound
import WvpCpc.GBC.ISPSentence
import WvpCpc.GBC.PIDGenericTheorem

namespace Cotorsion.GBC.ForcingOrder
open Wilson Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

def pidBinaryFormula : Elementary 0 2 := (SetFormula.all 1 PIDSyntax.dichotomy).compile fun _ => .var 0

theorem realize_pidBinaryFormula (N : NaturalNumbers h) (κ : M) :
    pidBinaryFormula.realize r Fin.elim0 ![N.set,κ] ↔ ∀ D, PID N D := by
  rw [pidBinaryFormula,SetFormula.realize_compile h]
  change (∀ D, PIDSyntax.dichotomy.interpret h Fin.elim0 (Function.update (fun _ => N.set) 1 D)) ↔ _
  apply forall_congr'
  intro D
  simpa [Function.update] using PIDSyntax.dichotomy_iff h
    (Function.update (fun _ => N.set) 1 D) N (by simp [Function.update])

def pidOrISPFormula := pidBinaryFormula.disj someISPFormula

theorem realize_pidOrISPFormula (N : NaturalNumbers h) (κ : M) :
    pidOrISPFormula.realize r Fin.elim0 ![N.set,κ] ↔ (∀ D, PID N D) ∨ ISPSyntax.SomeISP h N κ := by
  rw [pidOrISPFormula,Elementary.realize_disj,realize_pidBinaryFormula,realize_someISPFormula h]

namespace Generic
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section

/-- ISP in the generic extension gives a cofinal set with bounded colors in the ground model. -/
theorem bounded_of_someISP (N : NaturalNumbers h) (L : NaturalNumbers g.extension_model) {κ D : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (isp : ISPSyntax.SomeISP g.extension_model L (g.checked C κ)) : BoundedSubadditive N D := by
  obtain ⟨μ,om,_,_,big,le,I⟩ := isp
  apply g.bounded_of_extension C N L cc upper dir
  apply Wilson.DirectedSet.bounded_of_isp L om (om.1 _ big _ L.omega_mem_omegaOne) le I
  intro a sub cnt
  obtain ⟨A,ad,ca,bnd⟩ := g.ground_cover C N ok inf cc sub cnt
  obtain ⟨z,mz,ab⟩ := upper A ad ca
  refine ⟨_,(g.checked_mem C).2 mz,?_⟩
  intro x mx
  obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 (bnd x mx)
  exact (g.checked_subset C).2 (ab _ mi)

include g in
theorem bounded_of_forces_pidOrISP (N : NaturalNumbers h) {κ D p : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (pg : p ∈ G)
    (big : P.Forces uncountableFormula ![C.name κ,C.name N.set] p)
    (cases : P.Forces pidOrISPFormula ![C.name N.set,C.name κ] p) : BoundedSubadditive N D := by
  obtain ⟨L⟩ := naturalNumbers_exist g.extension_model
  have eq := g.checked_omega C N L
  have ep : (fun i => g.val (![C.name N.set,C.name κ] i))=![L.set,g.checked C κ] := by
    funext i
    fin_cases i
    · exact eq
    · rfl
  have ek : (fun i => g.val (![C.name κ,C.name N.set] i))=![g.checked C κ,L.set] := by
    funext i
    fin_cases i
    · rfl
    · exact eq
  have fp := (g.forcing_theorem pidOrISPFormula ![C.name N.set,C.name κ]).2 ⟨p,pg,cases⟩
  have fk := (g.forcing_theorem uncountableFormula ![C.name κ,C.name N.set]).2 ⟨p,pg,big⟩
  rw [ep,realize_pidOrISPFormula] at fp
  rw [ek,realize_uncountableFormula g.extension_model] at fk
  rcases fp with pid|isp
  · exact g.bounded_of_pid C N L ok inf cc upper dir fk (pid _)
  · exact g.bounded_of_someISP C N L ok inf cc upper dir isp

end
end Generic
end Cotorsion.GBC.ForcingOrder
