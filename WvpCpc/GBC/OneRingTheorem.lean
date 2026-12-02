import WvpCpc.GBC.OneRingPrecover
import WvpCpc.GBC.GraphExtensionSplitting
import WvpCpc.GBC.GraphThinning

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Theorem 2.1 for the ring Rκ and the module k of any fixed skeleton. -/
theorem theorem_2_1 (N : NaturalNumbers h) {κ S : M} (oκ : OrdinalIn r κ)
    (inf : SubsetOf r N.set κ) (initial : ∀ b, r b κ → ∀ f, ¬ Injection h κ b f)
    (colors : ColoringHypothesis h N κ) (sub : SubsetOf r S (objects h κ))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) κ f) → ∃! C, r C S ∧ Isomorphic h G C) :
    (SatisfiesWVP r classes ↔ SatisfiesCPC r classes) ∧ (SatisfiesCPC r classes ↔ PrecoverAssertion N κ S) := by
  have one_two := satisfiesCPC_of_satisfiesWVP h
  have two_three := precoverAssertion_of_satisfiesCPC N κ S
  have three_one (test : PrecoverAssertion N κ S) : SatisfiesWVP r classes := by
    apply (satisfiesWVP_iff h).2
    by_contra no
    obtain ⟨T⟩ := ReverseGraphSystem.of_not_wvp (h := h) no
    obtain ⟨U,large,inc⟩ := T.thin κ
    obtain ⟨C,cls,pair,fail⟩ := Presheaf.no_precover_of_colorings N oκ inf initial sub reps U large inc
      (fun j oj => colors.stages (large j oj))
    exact fail (test C cls pair)
  exact ⟨⟨one_two,three_one ∘ two_three⟩,⟨two_three,one_two ∘ three_one⟩⟩

/-- The skeleton in Theorem 2.1 can be chosen with the complete graph on κ as representative. -/
theorem exists_skeleton_theorem_2_1 (N : NaturalNumbers h) {κ : M} (oκ : OrdinalIn r κ)
    (inf : SubsetOf r N.set κ) (initial : ∀ b, r b κ → ∀ f, ¬ Injection h κ b f)
    (colors : ColoringHypothesis h N κ) :
    ∃ S, SubsetOf r S (objects h κ) ∧ r (completeGraph h κ) S ∧
      (∀ G, IsGraph r G → (∃ f, Injection h (h.first G) κ f) → ∃! C, r C S ∧ Isomorphic h G C) ∧
      (SatisfiesWVP r classes ↔ SatisfiesCPC r classes) ∧ (SatisfiesCPC r classes ↔ PrecoverAssertion N κ S) := by
  obtain ⟨S,sub,base,reps⟩ := skeleton h κ
  exact ⟨S,sub,base,reps,theorem_2_1 N oκ inf initial colors sub reps⟩

end
end Cotorsion.GBC.BoundedGraph
