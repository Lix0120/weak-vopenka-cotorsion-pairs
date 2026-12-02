import WvpCpc.GBC.PIDGenericDescent
import WvpCpc.GBC.PIDSentence

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section
include g

/-- The PID case of Proposition B.1(ii) for a generic filter containing the given condition. -/
theorem bounded_of_forces_pid (N : NaturalNumbers h) {κ D p : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (pg : p ∈ G)
    (big : P.Forces uncountableFormula ![C.name κ,C.name N.set] p)
    (pid : P.Forces pidAllFormula ![C.name N.set] p) : BoundedSubadditive N D := by
  obtain ⟨L⟩ := naturalNumbers_exist g.extension_model
  have eq := g.checked_omega C N L
  have ep : (fun i => g.val (![C.name N.set] i))=![L.set] := by
    funext i
    fin_cases i
    exact eq
  have ek : (fun i => g.val (![C.name κ,C.name N.set] i))=![g.checked C κ,L.set] := by
    funext i
    fin_cases i
    · rfl
    · exact eq
  have fp := (g.forcing_theorem pidAllFormula ![C.name N.set]).2 ⟨p,pg,pid⟩
  have fk := (g.forcing_theorem uncountableFormula ![C.name κ,C.name N.set]).2 ⟨p,pg,big⟩
  rw [ep,realize_pidAllFormula g.extension_model] at fp
  rw [ek,realize_uncountableFormula g.extension_model] at fk
  exact g.bounded_of_pid C N L ok inf cc upper dir fk (fp _)

theorem coloring_of_forces_pid (N : NaturalNumbers h) {κ p : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ) (pg : p ∈ G)
    (big : P.Forces uncountableFormula ![C.name κ,C.name N.set] p)
    (pid : P.Forces pidAllFormula ![C.name N.set] p) : BoundedGraph.ColoringHypothesis h N κ := by
  intro X _
  apply no_stronglyUnbounded_of_bounded N
  exact g.bounded_of_forces_pid C N ok inf cc (fun _ s i => BoundedGraph.upper_subsetsLE N ok inf s i)
    (BoundedGraph.directed_subsetsLE N ok inf) pg big pid

end
end Cotorsion.GBC.ForcingOrder.Generic
