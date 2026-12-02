import WvpCpc.GBC.ClassSystemRestriction

namespace Cotorsion.GBC.InternalModule.OrdinalSystem
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable {C : Fin 2 → Set M} {T : OrdinalSystem h R}
noncomputable section

private theorem index_self {a i : M} (hi : r i (indices h a)) : r i (indices h i) := by
  rcases mem_indices.1 hi with rfl | ⟨j,_,rfl⟩
  · exact zero_index _
  · exact succ_index ((h.mem_successor _ _).2 (Or.inl rfl))

private theorem index_lt_limit {a i : M} (oa : OrdinalIn r a) (ne : a ≠ h.emptySet)
    (lim : h.successor (h.unionSet a) ≠ a) (hi : r i (indices h a)) : r i a := by
  rcases index_le oa hi with lt | rfl
  · exact lt
  · rcases mem_indices.1 hi with e | ⟨j,hj,e⟩
    · exact (ne e).elim
    · exact (lim (by rw [← e,h.union_successor (Model.ordinal_mem oa hj)])).elim

namespace Stages
variable (P : Stages T C)

/-- For a nonzero limit λ, the elements of Pλ are in bijection with the compatible families in the Pα for α < λ. -/
theorem continuous (ring : RingAxioms h R) : P.system.Continuous := by
  intro lam ol ne lim _ s _ cs
  let y (i : M) := h.value (P.leg i i) (h.value s i)
  have cy : h.ClassMap y := (P.leg_class h.classMap_id h.classMap_id).apply h ((h.classMap_const s).apply h h.classMap_id)
  obtain ⟨_,d,fd,ed,_⟩ := cy.onSet h (indices h lam)
  have val (i : M) (hi : r i (indices h lam)) : h.value d i = y i := ed i hi
  have compare (a : M) (al : r a lam) (i : M) (hi : r i (indices h a)) :
      h.value (P.leg a i) (h.value s a) = y i := by
    have oa := Model.ordinal_mem ol al
    rcases index_le oa hi with ia | rfl
    · exact ((P.projection oa (Or.inl ia)).2 i (index_self hi) _ (cs.1 a al)).symm.trans
        (congrArg (h.value (P.leg i i)) (cs.2 a al i ia))
    · rfl
  have elem (i : M) (hi : r i (indices h lam)) : r (h.value d i) (h.value (T.star lam).U i) := by
    change r _ ((T.star lam).stage h i 0)
    rw [T.star_stage hi,val i hi]
    exact h.value_mem (P.leg_linear (index_ordinal ol hi) (index_self hi)).func (cs.1 i (index_lt_limit ol ne lim hi))
  have mem : r d ((T.star lam).limitCarrier h) := by
    refine h.mem_sections.2 ⟨h.IsFunction_of_values fd (fun i hi => h.mem_familyUnion (elem i hi)),elem,?_⟩
    intro i hi j hj edge
    obtain ⟨rfl,_⟩ := T.star_edge.1 edge
    change h.value ((T.star lam).transition h h.emptySet j) (h.value d j) = h.value d h.emptySet
    rw [T.star_arrow edge,val _ hj,val _ hi]
    have jl := index_lt_limit ol ne lim hj
    exact (P.leg_root (index_ordinal ol hj) (index_self hj) (cs.1 j jl)).trans (compare j jl _ (zero_index j))
  obtain ⟨x,hx,ex⟩ := (P.limit lam ol).realizes ring (T.star_wellFormed ol) mem
  have good (i : M) (hi : r i lam) : h.value (P.system.map i lam) x = h.value s i := by
    have oi := Model.ordinal_mem ol hi
    have res := P.projection ol (Or.inl hi)
    apply P.ext ring oi (h.value_mem res.1.func hx) (cs.1 i hi)
    intro j hj
    have jl := indices_mono ((h.ordinal_subset oi ol).2 (Or.inl hi)) j hj
    exact (res.2 j hj x hx).trans ((ex j jl).trans ((val j jl).trans (compare i hi j hj).symm))
  refine ⟨x,⟨hx,good⟩,fun z hz => P.ext ring ol hz.1 hx (fun i hi => ?_)⟩
  have il := index_lt_limit ol ne lim hi
  have res := P.projection ol (Or.inl il)
  exact (res.2 i (index_self hi) z hz.1).symm.trans
    ((congrArg (h.value (P.leg i i)) ((hz.2 i il).trans (good i il).symm)).trans (res.2 i (index_self hi) x hx))

end Stages

/-- The Ord-indexed nonsplitting construction in an arbitrary GBC model. -/
theorem continuous_no_sections (T : OrdinalSystem h R) (ring : RingAxioms h R) (cc : ∀ i, C i ∈ classes)
    (nonzero : ∀ a, OrdinalIn r a → ∃ x, r x (T.obj a 0) ∧ h.value (T.map h.emptySet a) x ≠ T.obj h.emptySet 1)
    (vanish : ∀ a, OrdinalIn r a → ∀ g, Linear h (R 0) (T.obj a) (T.obj (h.successor a)) g → ∀ x, r x (T.obj a 0) →
      h.value g x = T.obj (h.successor a) 1) :
    ∃ P : OrdinalSystem h R, P.Continuous ∧ ∀ a, OrdinalIn r a → ¬ HasSection h C R (P.obj (h.successor a)) (P.obj a) (P.map a (h.successor a)) := by
  obtain ⟨P⟩ := stages_exist T ring cc
  exact ⟨P.system,P.continuous ring,fun a oa => P.no_section oa (nonzero a oa) (vanish a oa)⟩

end
end Cotorsion.GBC.InternalModule.OrdinalSystem
