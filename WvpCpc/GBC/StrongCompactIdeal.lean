import WvpCpc.GBC.DualIdeal
import WvpCpc.GBC.FineIdealCover

namespace Cotorsion.GBC.Wilson
open DirectedSet BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The dual of the countably complete fine ultrafilter gives the ideal of Proposition B.1(i). -/
theorem fineIdeal_of_compact (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (sc : OmegaOneStronglyCompactSucc N κ) (X : M) :
    ∃ I : FineIdeal N κ X, I.forcing.SquareCC κ := by
  let D := subsetsLE h κ X
  obtain ⟨U,u,comp,cones⟩ := fine_ultrafilter_of_compact N ok inf sc X
  have fine (x : M) (mx : r x X) : r (omitting h D x) (UltraOn.dualIdeal h D U) := by
    let a := h.upair x x
    have ma : r a D := (mem_subsetsLE h).2 ⟨fun j m => (show j=x from or_self_iff.1 (h.mem_upair.1 m)) ▸ mx,
      CardLE.singleton N inf x⟩
    apply UltraOn.mem_dual.2
    refine ⟨fun _ m => (mem_omitting.1 m).1,?_⟩
    intro e
    obtain ⟨v,mv⟩ := u.nonempty (u.inter _ e _ (cones a ma))
    obtain ⟨om,co⟩ := h.mem_interSet.1 mv
    exact (mem_omitting.1 om).2 ((mem_cone.1 co).2 _ (h.mem_upair.2 (Or.inl rfl)))
  let I : FineIdeal N κ X := ⟨_,u.dual_isIdeal,fun _ sub sz => u.dual_complete comp sub sz,fine⟩
  exact ⟨I,u.quotient_squareCC (inf _ N.zero)⟩

end
end Cotorsion.GBC.Wilson
