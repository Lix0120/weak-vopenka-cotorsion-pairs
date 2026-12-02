import WvpCpc.GBC.Hartogs
import WvpCpc.GBC.FiniteCardinality

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

private theorem firstUncountable_exists : ∃ a, OrdinalIn r a ∧ ¬CardLE h a N.set ∧ ∀ i, r i a → CardLE h i N.set :=
  ModelOps.hartogs_exists h N.set

/-- The first uncountable ordinal inside the model. -/
def omegaOne := N.firstUncountable_exists.choose

theorem omegaOne_ordinal : OrdinalIn r N.omegaOne := N.firstUncountable_exists.choose_spec.1
theorem omegaOne_uncountable : ¬CardLE h N.omegaOne N.set := N.firstUncountable_exists.choose_spec.2.1
theorem countable_of_mem_omegaOne {i : M} (mi : r i N.omegaOne) : CardLE h i N.set := N.firstUncountable_exists.choose_spec.2.2 i mi

theorem mem_omegaOne_of_countable {a : M} (oa : OrdinalIn r a) (small : CardLE h a N.set) : r a N.omegaOne := by
  rcases h.ordinal_trichotomy oa N.omegaOne_ordinal with lt | eq | gt
  · exact lt
  · exact (N.omegaOne_uncountable (eq ▸ small)).elim
  · exact (N.omegaOne_uncountable ((CardLE.of_subset (oa.1 _ gt)).trans small)).elim

theorem omega_mem_omegaOne : r N.set N.omegaOne := N.mem_omegaOne_of_countable N.ordinal (CardLE.of_subset (fun _ m => m))
theorem omega_subset_omegaOne : SubsetOf r N.set N.omegaOne := N.omegaOne_ordinal.1 _ N.omega_mem_omegaOne

theorem countable_successor {a : M} (small : CardLE h a N.set) : CardLE h (h.successor a) N.set := by
  have incl : SubsetOf r (h.successor a) (h.unionPair a (h.upair a a)) := fun x m => h.mem_unionPair.2
    (((h.mem_successor _ _).1 m).elim (fun e => Or.inr (h.mem_upair.2 (Or.inl e))) Or.inl)
  exact (CardLE.of_subset incl).trans (CardLE.union_pair N N.ordinal (fun _ m => m) small (CardLE.singleton N (fun _ m => m) _))

theorem omegaOne_successor {a : M} (ma : r a N.omegaOne) : r (h.successor a) N.omegaOne :=
  N.mem_omegaOne_of_countable (h.successor_ordinal (Model.ordinal_mem N.omegaOne_ordinal ma)) (N.countable_successor (N.countable_of_mem_omegaOne ma))

/-- Every countable subset of ω₁ has a strict upper bound in ω₁. -/
theorem omegaOne_regular {A : M} (sub : SubsetOf r A N.omegaOne) (small : CardLE h A N.set) :
    ∃ j, r j N.omegaOne ∧ ∀ i, r i A → r i j := by
  let images := h.classImage h.classMap_successor A
  let j := h.unionSet images
  have oj : OrdinalIn r j := h.union_ordinal (fun t mt => by
    obtain ⟨i,mi,rfl⟩ := (h.mem_classImage h.classMap_successor _ _).1 mt
    exact h.successor_ordinal (Model.ordinal_mem N.omegaOne_ordinal (sub _ mi)))
  have sj : CardLE h j N.set := CardLE.indexed_union N h.classMap_successor N.ordinal (fun _ m => m) small
    (fun i mi => N.countable_successor (N.countable_of_mem_omegaOne (sub i mi)))
  exact ⟨j,N.mem_omegaOne_of_countable oj sj,fun i mi => (h.mem_unionSet _ _).2
    ⟨_,(h.mem_classImage h.classMap_successor _ _).2 ⟨i,mi,rfl⟩,(h.mem_successor _ _).2 (Or.inl rfl)⟩⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
