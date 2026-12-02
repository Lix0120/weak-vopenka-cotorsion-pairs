import WvpCpc.GBC.FineIdeal
import WvpCpc.GBC.StrongCompactIdeal
import WvpCpc.GBC.OneRingTheorem

namespace Cotorsion.GBC
open Wilson Wilson.DirectedSet BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Proposition B.1(i), for the material quotient by each fine ideal. -/
theorem proposition_B_1_i (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (ideals : ∀ X, (∀ f, ¬Injection h X κ f) → ∃ I : FineIdeal N κ X, I.forcing.SquareCC κ) :
    ColoringHypothesis h N κ := by
  intro X large
  let D := subsetsLE h κ X
  have bigger : ∀ f, ¬Injection h D κ f := fun f hf => by
    obtain ⟨g,inj⟩ := (cardLE_subsetsLE N inf X).trans ⟨f,hf⟩
    exact large g inj
  obtain ⟨I,cc⟩ := ideals D bigger
  exact no_stronglyUnbounded_of_bounded N (I.bounded_of_fine (CardLE.of_subset inf)
    (fun _ sub size => upper_subsetsLE N ok inf sub size) (directed_subsetsLE N ok inf) cc)

/-- If κ⁺ is ω₁-strongly compact, WVP is equivalent to CPC by Proposition B.1 and Theorem 2.1. -/
theorem wvp_iff_cpc_of_stronglyCompact (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (initial : ∀ b, r b κ → ∀ f, ¬Injection h κ b f) (sc : OmegaOneStronglyCompactSucc N κ) :
    SatisfiesWVP r classes ↔ SatisfiesCPC r classes := by
  have colors := proposition_B_1_i N ok inf (fun X _ => fineIdeal_of_compact N ok inf sc X)
  obtain ⟨_,_,_,_,eqn,_⟩ := exists_skeleton_theorem_2_1 N ok inf initial colors
  exact eqn

end
end Cotorsion.GBC
