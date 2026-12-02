import WvpCpc.GBC.CoherentTestModule
import WvpCpc.GBC.CoherentGraphTest

namespace Cotorsion.GBC
open Wilson BoundedGraph InternalModule InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Corollary A.1 in every two-sorted GBC model. -/
theorem corollary_A_1 (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (initial : ∀ b, r b κ → ∀ f, ¬ Injection h κ b f) (colors : ColoringHypothesis h N κ) :
    ∃ (S : RingFields M) (Y : Fields M), RingAxioms h S ∧ RightModule h S Y ∧ RightCoherent N S ∧
      (∃ x, r x (Y 0) ∧ ∀ y, r y (Y 0) → ∃ s, r s (S 0) ∧ h.bin (Y 3) s x=y) ∧
      (∃ l q, ExactSequence h (S 0) (rightRegular h S) (rightRegular h S) Y l q) ∧
      let prec := ∀ C : Fin 2 → Set M, (∀ i, C i ∈ classes) → IsPair h C S →
        ∃ P p, IsPrecover h C S P Y p
      (SatisfiesWVP r classes ↔ prec) ∧ (SatisfiesCPC r classes ↔ prec) := by
  obtain ⟨A,sub,base,reps⟩ := skeleton h κ
  let R := (twoElementAlgebra N κ A).fields
  let k := (Presheaf.linearization N (Presheaf.terminal h) κ A).fields
  obtain ⟨G,mG,coherent,cyclic,resolution,⟨D⟩,epi⟩ := Presheaf.coherent_test_module N sub base reps
  let S := ring (h:=h) R G
  let Y := phi (h:=h) R G k
  have ringS := ring_axioms mG
  have mY := phi_module mG (Presheaf.rightModule N (Presheaf.terminal h) κ A)
  let prec := ∀ C : Fin 2 → Set M, (∀ i, C i ∈ classes) → IsPair h C S → ∃ P p, IsPrecover h C S P Y p
  have cp : SatisfiesCPC r classes → prec := fun cpc C cls pair =>
    exists_precover_of_satisfiesCPC cpc cls ringS pair ((isModule_iff_rightModule h C S Y).2 mY)
  have wvp : prec → SatisfiesWVP r classes := by
    intro test
    apply (satisfiesWVP_iff h).2
    by_contra no
    obtain ⟨T⟩ := ReverseGraphSystem.of_not_wvp (h:=h) no
    obtain ⟨V,large,grow⟩ := T.thin κ
    obtain ⟨C,cls,pair,fail⟩ := Presheaf.no_precover_phi N ok inf initial colors sub reps V large grow mG D epi
    exact fail (test C cls pair)
  have wc := satisfiesCPC_of_satisfiesWVP h
  exact ⟨S,Y,ringS,mY,coherent,cyclic,resolution,⟨cp ∘ wc,wvp⟩,⟨cp,wc ∘ wvp⟩⟩

end
end Cotorsion.GBC
