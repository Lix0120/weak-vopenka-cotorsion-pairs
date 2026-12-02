import WvpCpc.GBC.RelationalLabel

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {J B : M} {V : InverseSystems h J B} {b : M}

theorem Section.wins {s : M} (sec : V.Section b s) {i : M} (mi : r i J) : V.Wins b i (h.value s i) := by
  obtain ⟨f,_,attack⟩ := (V.game b).losing_strategy
  have full : SubsetOf r J J := fun _ x => x
  have hs : (V.onSubset full).Section b s := ⟨sec.func,sec.mem,sec.restrict⟩
  apply V.wins_of_section b full hs (f:=f) _ attack i mi
  intro j mj lost
  have legal := (attack _ ((V.pair_mem_positions b).2 ⟨mj,sec.mem j mj⟩) lost).1
  exact (mem_cone.1 legal).1

theorem DifferenceSupports.section_unique_of_no_thread (S : V.DifferenceSupports b) (N : NaturalNumbers h) {X : M}
    (request : ∀ i, r i J → ∀ v, r v X → ∃ j, r j J ∧ SubsetOf r i j ∧ r v j)
    (empty : IsEmpty (S.CollapseThread N X)) {s t : M} (hs : V.Section b s) (ht : V.Section b t) : s=t := by
  have eq (i : M) (mi : r i J) : h.value s i=h.value t i := by
    by_contra ne
    obtain ⟨c,mc⟩ := S.nonempty mi (hs.mem i mi) (ht.mem i mi) ne
    exact empty.false (Classical.choice (S.thread_of_difference N request (hs.wins mi) (ht.wins mi) mc))
  exact h.function_ext hs.func (h.IsFunction_of_values ht.func (fun i mi => (eq i mi) ▸ h.value_mem hs.func mi)) eq
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson Wilson.DirectedSet InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ a : M} (P : T.ChartAt κ)
local notation "F" => Presheaf.stage T a
local notation "z" => T.distinguished a P.stage
local notation "k" => TwoElementRing.coefficients N
noncomputable section

/-- In the coordinates of the augmentation kernel an affine family has a unique section. -/
theorem affine_unique_section (oa : OrdinalIn r a) (bound : κ=N.omegaOne)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    (t : P.Translations F k z) :
    ∃! f, (t.affineSystem (T.distinguished_mem oa P.ord)).Section h.emptySet f := by
  have mz : r z ((F).obj P.H) := T.distinguished_mem oa P.ord
  let S := t.differenceSupports mz
  have empty : IsEmpty (S.CollapseThread N (h.first P.H)) := ⟨fun e => P.no_nonbase_thread oa inc
    e.stage_class e.label_class e.stage_mem e.label_mem e.cover e.extend⟩
  have count : CardLE h (k).carrier N.set := CardLE.of_subset (fun x mx => by
    obtain ⟨i,rfl⟩ := (TwoElementRing.mem_carrier h).1 mx
    cases i
    · exact N.zero
    · exact N.succ N.zero)
  obtain ⟨f,hf⟩ := (t.affine_section_or_collapse mz bound count).resolve_right (fun t => empty.false (Classical.choice t))
  have oi := (bound.symm ▸ N.omegaOne_ordinal : OrdinalIn r κ)
  have inf := (bound.symm ▸ N.omega_subset_omegaOne : SubsetOf r N.set κ)
  refine ⟨f,hf,fun t ht => S.section_unique_of_no_thread N ?_ empty ht hf⟩
  intro U mu x mx
  obtain ⟨sub,small⟩ := (mem_smallSubsets h).1 mu
  let V := h.unionPair U (h.upair x x)
  exact ⟨V,(mem_smallSubsets h).2 ⟨fun _ m => (h.mem_unionPair.1 m).elim (fun y => sub _ y)
    (fun y => (or_self_iff.1 (h.mem_upair.1 y)) ▸ mx),CardLE.union_pair N oi inf small (CardLE.singleton N inf x)⟩,
    fun _ m => h.mem_unionPair.2 (Or.inl m),h.mem_unionPair.2 (Or.inr (h.mem_upair.2 (Or.inl rfl)))⟩

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
