import WvpCpc.GBC.ClassSystem
import WvpCpc.GBC.RelationTuples
import WvpCpc.GBC.WilsonFinite

namespace Cotorsion.GBC.InternalModule.OrdinalSystem
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable (T : OrdinalSystem h R)
noncomputable section

/-- The index for A₀ and the indices for the factors A_{ξ+1}, ξ < α. -/
def indices (h : Model r classes) (a : M) := h.unionPair (h.successor h.emptySet) (h.classImage h.classMap_successor a)

theorem mem_indices {a i : M} : r i (indices h a) ↔ i = h.emptySet ∨ ∃ x, r x a ∧ h.successor x = i := by
  simp [indices,h.mem_classImage]

theorem indices_class : h.ClassMap (indices h) := h.classMap_unionPair (h.classMap_const _) (h.classMap_classImage h.classMap_successor h.classMap_id)

theorem zero_index (a : M) : r h.emptySet (indices h a) := mem_indices.2 (Or.inl rfl)
theorem succ_index {a x : M} (xa : r x a) : r (h.successor x) (indices h a) := mem_indices.2 (Or.inr ⟨x,xa,rfl⟩)
theorem indices_mono {a b : M} (sub : SubsetOf r a b) : SubsetOf r (indices h a) (indices h b) := by
  intro i hi
  rcases mem_indices.1 hi with e | ⟨x,xa,e⟩
  · exact mem_indices.2 (Or.inl e)
  · exact mem_indices.2 (Or.inr ⟨x,sub x xa,e⟩)

theorem index_ordinal {a i : M} (oa : OrdinalIn r a) (hi : r i (indices h a)) : OrdinalIn r i := by
  rcases mem_indices.1 hi with rfl | ⟨x,xa,rfl⟩
  · exact h.empty_ordinal
  · exact h.successor_ordinal (Model.ordinal_mem oa xa)

theorem index_le {a i : M} (oa : OrdinalIn r a) (hi : r i (indices h a)) : r i a ∨ i = a := by
  rcases mem_indices.1 hi with rfl | ⟨x,xa,rfl⟩
  · exact (h.ordinal_subset h.empty_ordinal oa).1 (fun z hz => (h.not_mem_empty z hz).elim)
  · exact (h.ordinal_subset (h.successor_ordinal (Model.ordinal_mem oa xa)) oa).1
      (fun t ht => ((h.mem_successor _ _).1 ht).elim (fun e => e ▸ xa) (oa.1 x xa t))

private def field (k : Fin 4) (a : M) := h.table (fun p => T.obj (h.second p) k) (h.classMap_second.comp h (T.obj_class k)) a (indices h a)
private theorem field_class (k : Fin 4) : h.ClassMap (T.field k) := Model.ClassMap.table h (h.classMap_second.comp h (T.obj_class k)) indices_class
private theorem field_value {k : Fin 4} {a i : M} (hi : r i (indices h a)) : h.value (T.field k a) i = T.obj i k := by
  simp [field,h.table_val _ _ _ _ hi]
private def edges (h : Model r classes) (a : M) := h.product (h.successor h.emptySet) (indices h a)
private theorem edges_class : h.ClassMap (edges h) := h.classMap_product (h.classMap_const _) indices_class
private def arrows (a : M) := h.table (fun p => T.arrow (h.second p)) (h.classMap_second.comp h T.arrow_class) a (edges h a)
private theorem arrows_class : h.ClassMap T.arrows := Model.ClassMap.table h (h.classMap_second.comp h T.arrow_class) edges_class

/-- The diagram with arrows A_{ξ+1} → A₀. Its limit is Pα. -/
def star (a : M) : Diagram M := ⟨indices h a,T.field 0 a,T.field 1 a,T.field 2 a,T.field 3 a,edges h a,T.arrows a⟩

theorem star_class : h.ClassMap (fun a => (T.star a).code h) := indices_class.pair h ((T.field_class 0).pair h
  ((T.field_class 1).pair h ((T.field_class 2).pair h ((T.field_class 3).pair h (edges_class.pair h T.arrows_class)))))

theorem star_stage {a i : M} (hi : r i (indices h a)) : (T.star a).stage h i = T.obj i := by
  funext k
  fin_cases k <;> exact T.field_value hi

theorem star_edge {a i j : M} : r (h.opair i j) (T.star a).E ↔ i = h.emptySet ∧ r j (indices h a) := by simp [star,edges,h.pair_mem_product]

theorem star_arrow {a i j : M} (he : r (h.opair i j) (T.star a).E) : (T.star a).transition h i j = T.map i j := by
  change r (h.opair i j) (edges h a) at he
  simp [Diagram.transition,star,arrows,h.table_val _ _ _ _ he,map]

theorem star_wellFormed {a : M} (oa : OrdinalIn r a) : (T.star a).WellFormed h R := by
  refine ⟨fun i hi => T.star_stage hi ▸ T.module i (index_ordinal oa hi),?_⟩
  intro i hi j hj he
  obtain ⟨rfl,_⟩ := T.star_edge.1 he
  rw [T.star_stage hi,T.star_stage hj,T.star_arrow he]
  have oj := index_ordinal oa hj
  exact T.linear _ j oj ((h.ordinal_subset h.empty_ordinal oj).1 (fun z hz => (h.not_mem_empty z hz).elim))

end
end Cotorsion.GBC.InternalModule.OrdinalSystem
