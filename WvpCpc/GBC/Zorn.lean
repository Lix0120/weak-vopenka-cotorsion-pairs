import WvpCpc.GBC.ClassConditions
import WvpCpc.GBC.InternalOrdinals
import WvpCpc.GBC.DependentRecursion
import WvpCpc.GBC.QuotientSets

namespace Cotorsion.GBC.Model
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

include h in
/-- Every set of ordinals is bounded by an ordinal. -/
theorem exists_ordinal_above (X : M) : ∃ b, OrdinalIn r b ∧ ∀ a, r a X → OrdinalIn r a → r a b := by
  obtain ⟨Y,hy⟩ := h.separate (Elementary.ordinal (k := 0) (n := 1) 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 X
  have part (a : M) : r a Y ↔ r a X ∧ OrdinalIn r a := by simpa using hy a
  have o := h.union_ordinal (fun x hx => ((part x).1 hx).2)
  refine ⟨_,h.successor_ordinal o,fun a hx oa => ?_⟩
  apply (h.mem_successor _ _).2
  exact ((h.ordinal_subset oa o).1 (fun z hz => (h.mem_unionSet _ _).2 ⟨a,(part _).2 ⟨hx,oa⟩,hz⟩)).symm

/-- No class injection from the ordinals of a GBC model has range in a set of the model. -/
theorem exists_ordinal_outside {f : M → M} (hf : h.ClassMap f)
    (inj : ∀ a, OrdinalIn r a → ∀ b, OrdinalIn r b → f a = f b → a = b) (X : M) :
    ∃ a, OrdinalIn r a ∧ ¬ r (f a) X := by
  classical
  let inv := {z | ∃ x a, z = h.opair x a ∧ OrdinalIn r a ∧ x = f a}
  have hi : inv ∈ classes := by
    let φ : Elementary 1 2 := (Elementary.ordinal 0).conj (.relation 0 0 1)
    have cls := h.elementary_graph φ ![h.classGraph f] (fun i => by fin_cases i; exact hf) Fin.elim0
    simpa only [φ,Elementary.realize_conj,Elementary.realize_ordinal,Elementary.realize_relation,h.rel_classGraph,
      Matrix.cons_val_zero,Fin.cons_zero,Fin.cons_one] using cls
  have eqn (x a : M) : Rel r inv x a ↔ OrdinalIn r a ∧ x = f a := by
    rw [h.rel_iff]
    constructor
    · rintro ⟨y,b,e,ob,fy⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      exact ⟨ob,fy⟩
    · exact fun H => ⟨x,a,rfl,H⟩
  obtain ⟨g,hg,val⟩ := h.choiceMap hi
  obtain ⟨Z,t,ht,gt,_⟩ := hg.onSet h X
  obtain ⟨b,ob,bound⟩ := h.exists_ordinal_above Z
  refine ⟨b,ob,fun hb => ?_⟩
  have e := (eqn _ _).1 (val (f b) ⟨b,(eqn _ _).2 ⟨ob,rfl⟩⟩)
  have gb : g (f b) = b := inj _ e.1 b ob e.2.symm
  have m := h.value_mem ht hb
  rw [gt _ hb,gb] at m
  exact h.mem_irrefl b (bound b m ob)

include h in
/-- Zorn's lemma for a class relation on the elements of a set in a GBC model. -/
theorem zorn (X : M) {L : Set M} (hl : L ∈ classes)
    (irr : ∀ x, r x X → ¬ Rel r L x x)
    (trans : ∀ {x y z}, Rel r L x y → Rel r L y z → Rel r L x z)
    (upper : ∀ C, SubsetOf r C X →
      (∀ x, r x C → ∀ y, r y C → x = y ∨ Rel r L x y ∨ Rel r L y x) →
      ∃ u, r u X ∧ ∀ x, r x C → x = u ∨ Rel r L x u) :
    ∃ x, r x X ∧ ∀ y, r y X → ¬ Rel r L x y := by
  classical
  by_contra! bigger
  let Q (s y : M) := r y X ∧ ∀ i x, GraphEntry r s i x → Rel r L x y
  let F := {z | ∃ s y, z = h.opair s y ∧ Q s y}
  have cls : F ∈ classes := by
    let φ : Elementary 1 3 := (Elementary.mem 0 2).conj (.all (.all ((Elementary.entry 3 1 0).imp (.relation 0 0 2))))
    have H := h.elementary_graph φ (fun _ => L) (fun _ => hl) ![X]
    simpa only [φ,Elementary.realize_conj,Elementary.realize,Elementary.realize_entry,Elementary.realize_relation,
      Fin.cons_zero,Fin.cons_one,Fin.cons_succ,Matrix.cons_val_zero] using H
  have step (s y : M) : Rel r F s y ↔ Q s y := by
    rw [h.rel_iff]
    constructor
    · rintro ⟨t,z,e,ok⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      exact ok
    · exact fun ok => ⟨s,y,rfl,ok⟩
  have next (a : M) (oa : OrdinalIn r a) (s : M) (hs : History r F a s) : ∃ y, Rel r F s y := by
    have idx {i x} (e : GraphEntry r s i x) : r i a := h.inDomain_opair.1 (hs.1 _ (h.graphEntry_iff.1 e))
    have past {i x} (e : GraphEntry r s i x) : r x X ∧ ∀ j, r j i → ∀ y, GraphEntry r s j y → Rel r L y x := by
      obtain ⟨t,ht,hh⟩ := hs.2.2 i (idx e) x e
      obtain ⟨hx,prev⟩ := (step _ _).1 hh
      exact ⟨hx,fun j hj y ey => prev j y ((h.restriction_entry ht _ _).2 ⟨ey,hj⟩)⟩
    have sub : SubsetOf r (h.range s) X := fun x hx => by
      obtain ⟨i,e⟩ := h.mem_range.1 hx
      exact (past e).1
    obtain ⟨u,hu,ub⟩ := upper (h.range s) sub (fun x hx y hy => by
      obtain ⟨i,ex⟩ := h.mem_range.1 hx
      obtain ⟨j,ey⟩ := h.mem_range.1 hy
      rcases h.ordinal_trichotomy (ordinal_mem oa (idx ex)) (ordinal_mem oa (idx ey)) with ij | eqn | ji
      · exact Or.inr (Or.inl ((past ey).2 _ ij _ ex))
      · subst j
        exact Or.inl ((hs.2.1 i (idx ex)).unique ex ey)
      · exact Or.inr (Or.inr ((past ex).2 _ ji _ ey)))
    obtain ⟨y,hy,uy⟩ := bigger u hu
    refine ⟨y,(step _ _).2 ⟨hy,fun i x e => ?_⟩⟩
    rcases ub x (h.mem_range.2 ⟨i,e⟩) with rfl | xu
    · exact uy
    · exact trans xu uy
  obtain ⟨G,hG,idx,rec⟩ := h.dependent_recursion cls next
  let f := h.classValue G
  have val {a : M} (oa : OrdinalIn r a) : Rel r G a (f a) := h.classValue_rel (rec a oa).1.exists
  have map : h.ClassMap f := h.classMap_classValue hG (fun a x y ex ey => by
    obtain ⟨p,hp,e⟩ := ex
    obtain ⟨b,z,ob,e'⟩ := idx p hp
    have ab := (h.opair_inj ((h.ordered_iff.1 e).symm.trans (h.ordered_iff.1 e'))).1
    exact (rec a (ab ▸ ob)).1.unique ⟨p,hp,e⟩ ey)
  have bounds {a : M} (oa : OrdinalIn r a) : r (f a) X ∧ ∀ i, r i a → Rel r L (f i) (f a) := by
    obtain ⟨_,s,hs,_,hy⟩ := rec a oa
    obtain ⟨ok,uu⟩ := (step _ _).1 (hy _ (val oa))
    exact ⟨ok,fun i hi => uu i _ ((h.initial_entry hs _ _).2 ⟨val (ordinal_mem oa hi),hi⟩)⟩
  have inj (a : M) (oa : OrdinalIn r a) (b : M) (ob : OrdinalIn r b) (eqn : f a = f b) : a = b := by
    rcases h.ordinal_trichotomy oa ob with ab | e | ba
    · exact (irr _ (bounds ob).1 (eqn ▸ (bounds ob).2 _ ab)).elim
    · exact e
    · exact (irr _ (bounds oa).1 (eqn.symm ▸ (bounds oa).2 _ ba)).elim
  obtain ⟨a,oa,no⟩ := h.exists_ordinal_outside map inj X
  exact no (bounds oa).1

end Cotorsion.GBC.Model
