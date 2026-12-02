import WvpCpc.GBC.FineIdealQuotient
import WvpCpc.GBC.OneRingPrecover

namespace Cotorsion.GBC
open Wilson InternalModule.DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def omitting (h : Model r classes) (V x : M) :=
  h.classSection (h.class_neg (h.classMap_first.membership h h.classMap_second)) x V

theorem mem_omitting {V x a : M} : r a (omitting h V x) ↔ r a V ∧ ¬r x a := by
  simp only [omitting,h.mem_classSection,Set.mem_compl_iff,Set.mem_setOf_eq,h.first_pair,h.second_pair]

/-- A countably complete fine ideal on the subsets of X of cardinality at most κ. -/
structure FineIdeal (N : NaturalNumbers h) (κ X : M) where
  J : M
  ideal : SetIdeal h (BoundedGraph.subsetsLE h κ X) J
  countablyComplete : ∀ F, SubsetOf r F J → CardLE h F N.set → r (h.unionSet F) J
  fine : ∀ x, r x X → r (omitting h (BoundedGraph.subsetsLE h κ X) x) J

namespace FineIdeal
variable {N : NaturalNumbers h} {κ X : M} (I : FineIdeal N κ X)

abbrev forcing := I.ideal.forcing

/-- If the union of the Sₙ contains all small sets containing x, positive refinements below
some Sₙ are dense. -/
theorem cover {x : M} (mx : r x X) {S : M → M} (cls : h.ClassMap S)
    (covering : ∀ a, r a (BoundedGraph.subsetsLE h κ X) → r x a → ∃ n, r n N.set ∧ r a (S n))
    {p : M} (mp : r p I.forcing.carrier) :
    ∃ q, r q I.forcing.carrier ∧ I.forcing.Le q p ∧ ∃ n, r n N.set ∧ SetIdeal.BelowSet h I.J q (S n) := by
  let V := BoundedGraph.subsetsLE h κ X
  let A := chosenMember h p
  obtain ⟨pow,_,positive⟩ := I.ideal.positive_rep mp
  have subA : SubsetOf r A V := (h.mem_powerSet _ _).1 pow
  let cB := h.classMap_interSet (h.classMap_const A) cls
  let F := h.classImage cB N.set
  have mF {y : M} : r y F ↔ ∃ n, r n N.set ∧ h.interSet A (S n)=y := h.mem_classImage cB N.set y
  have ne : ∃ n, r n N.set ∧ ¬r (h.interSet A (S n)) I.J := by
    by_contra! all
    have small := I.countablyComplete F (fun y my => by
      obtain ⟨n,mn,rfl⟩ := mF.1 my
      exact all n mn) (CardLE.image_le cB)
    apply positive (I.ideal.lower (I.ideal.union small (I.fine x mx)) ?_)
    intro a ma
    by_cases xa : r x a
    · obtain ⟨n,mn,ms⟩ := covering a (subA a ma) xa
      exact h.mem_unionPair.2 (Or.inl ((h.mem_unionSet _ _).2 ⟨_,mF.2 ⟨n,mn,rfl⟩,h.mem_interSet.2 ⟨ma,ms⟩⟩))
    · exact h.mem_unionPair.2 (Or.inr (mem_omitting.2 ⟨subA a ma,xa⟩))
  obtain ⟨n,mn,pos⟩ := ne
  let B := h.interSet A (S n)
  have b : r B (h.powerSet V) := (h.mem_powerSet _ _).2 fun a ma => subA a (h.mem_interSet.1 ma).1
  let q := SetIdeal.classOf h V I.J B
  have mq := (I.ideal.mk_positive b).2 pos
  obtain ⟨bp,eq,_⟩ := I.ideal.positive_rep mq
  have qb := ((I.ideal.mk_eq bp b).1 eq).1
  exact ⟨q,mq,(SetIdeal.mem_order mq mp).2 (I.ideal.leMod_trans qb (I.ideal.leMod_of_subset
    (fun _ m => (h.mem_interSet.1 m).1))),n,mn,I.ideal.leMod_trans qb (I.ideal.leMod_of_subset
    (fun _ m => (h.mem_interSet.1 m).2))⟩

end FineIdeal
end
end Cotorsion.GBC
