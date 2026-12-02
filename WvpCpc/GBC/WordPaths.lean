import WvpCpc.GBC.WordFold

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

private theorem function_subset {X n m p q : M} (fp : IsFunction r n X p) (fq : IsFunction r m X q) (sub : SubsetOf r p q) :
    SubsetOf r n m ∧ ∀ i, r i n → h.value p i = h.value q i := by
  have entry (i : M) (mi : r i n) := h.graphEntry_iff.2 (sub _ (h.graphEntry_iff.1 (h.entry_value fp mi)))
  have dom (i : M) (mi : r i n) : r i m := h.domain_of_function fq ▸ (h.mem_domain.2 ⟨_,entry i mi⟩)
  exact ⟨dom,fun i mi => (h.value_eq_of_entry fq (dom i mi) (entry i mi)).symm⟩

theorem prefix_succ_cases {X n m p q : M} (om : OrdinalIn r m) (fp : IsFunction r m X p)
    (fq : IsFunction r (h.successor n) X q) (sub : SubsetOf r p q) : p=q ∨ SubsetOf r p (h.restrict q n) := by
  obtain ⟨dom,agree⟩ := function_subset fp fq sub
  have fr := h.restrict_function (f := q) (A := n) (fun i mi => h.value_mem fq ((h.mem_successor _ _).2 (Or.inr mi)))
  by_cases last : r n m
  · have eq := h.extensional m (h.successor n) (fun i => ⟨dom i,fun mi =>
      ((h.mem_successor _ _).1 mi).elim (fun e => e ▸ last) (om.1 n last i)⟩)
    subst m
    exact Or.inl (h.function_ext fp fq agree)
  · have sm (i : M) (mi : r i m) : r i n :=
      ((h.mem_successor _ _).1 (dom i mi)).resolve_left (fun e => last (e ▸ mi))
    exact Or.inr (subset_of_prefix fp fr sm (fun i mi => (h.restrict_value q (sm i mi)).trans (agree i mi).symm))

/-- A transitive relation on words holds along every inclusion when it holds at every one-letter extension. -/
theorem prefix_induction (X : M) {R : M → M → Prop}
    (cr : ∀ {p q : M → M}, h.ClassMap p → h.ClassMap q → {t | R (p t) (q t)} ∈ classes)
    (refl : ∀ p, r p (N.words X) → R p p)
    (trans : ∀ p q w, R p q → R q w → R p w)
    (one : ∀ n, r n N.set → ∀ w, IsFunction r (h.successor n) X w → R (h.restrict w n) w)
    {p q : M} (mp : r p (N.words X)) (mq : r q (N.words X)) (pq : SubsetOf r p q) : R p q := by
  let C := {w | ∀ t, r t (N.words X) → SubsetOf r t w → R t w}
  have cc : C ∈ classes := h.all_mem_class (h.classMap_const _) (h.implication_class
    (h.subset_class h.classMap_second h.classMap_first) (cr h.classMap_second h.classMap_first))
  have proof : q ∈ C := by
    apply N.word_induction cc _ _ mq
    · intro w fw t mt tw
      have ew := h.extensional w h.emptySet (fun z => ⟨fun mz => by
        obtain ⟨i,_,mi,_,_⟩ := fw.1 z mz
        exact (h.not_mem_empty i mi).elim,fun m => (h.not_mem_empty _ m).elim⟩)
      have eq := h.extensional t w (fun z => ⟨tw z,fun mz => (h.not_mem_empty z (ew ▸ mz)).elim⟩)
      exact eq ▸ refl t mt
    · intro n mn w fw ih t mt tw
      obtain ⟨m,mm,ft⟩ := N.mem_words.1 mt
      rcases prefix_succ_cases (Model.ordinal_mem N.ordinal mm) ft fw tw with eq | pre
      · exact eq ▸ refl t mt
      · exact trans _ _ _ (ih t mt pre) (one n mn w fw)
  exact proof p mp pq

end
end Cotorsion.GBC.Wilson.NaturalNumbers
