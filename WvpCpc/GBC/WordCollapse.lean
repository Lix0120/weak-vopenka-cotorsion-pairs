import WvpCpc.GBC.RelationalHomName

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

private def wordOrder (X : M) := (h.separation _ (h.subset_class h.classMap_second h.classMap_first) (h.product (N.words X) (N.words X))).choose

private theorem mem_wordOrder {X p q : M} : r (h.opair q p) (N.wordOrder X) ↔
    (r q (N.words X) ∧ r p (N.words X)) ∧ SubsetOf r p q := by
  simp only [wordOrder,(h.separation _ (h.subset_class h.classMap_second h.classMap_first) (h.product (N.words X) (N.words X))).choose_spec,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem empty_word (X : M) : r h.emptySet (N.words X) := N.mem_words.2 ⟨h.emptySet,N.zero_mem,
  fun _ m => (h.not_mem_empty _ m).elim,fun _ m => (h.not_mem_empty _ m).elim⟩

/-- The forcing of finite sequences in X, ordered by extension. -/
def collapse (X : M) : ForcingOrder h where
  carrier := N.words X
  order := N.wordOrder X
  typed _ mt := ((h.separation _ (h.subset_class h.classMap_second h.classMap_first) (h.product (N.words X) (N.words X))).choose_spec _).1 mt |>.1
  nonempty := ⟨_,N.empty_word X⟩
  refl _ mp := N.mem_wordOrder.2 ⟨⟨mp,mp⟩,fun _ m => m⟩
  trans _ mp _ _ _ mu pq qu := N.mem_wordOrder.2 ⟨⟨mp,mu⟩,fun x mx => (N.mem_wordOrder.1 pq).2 x ((N.mem_wordOrder.1 qu).2 x mx)⟩
  antisymm p _ q _ pq qp := h.extensional p q (fun x => ⟨(N.mem_wordOrder.1 qp).2 x,(N.mem_wordOrder.1 pq).2 x⟩)

theorem collapse_le {X p q : M} (mp : r p (N.words X)) (mq : r q (N.words X)) :
    (N.collapse X).Le q p ↔ SubsetOf r p q := ⟨fun e => (N.mem_wordOrder.1 e).2,fun e => N.mem_wordOrder.2 ⟨⟨mq,mp⟩,e⟩⟩

theorem subset_of_prefix {X n m p q : M} (fp : IsFunction r n X p) (fq : IsFunction r m X q) (nm : SubsetOf r n m)
    (pref : Word.Prefix h n q p) : SubsetOf r p q := by
  intro u mu
  obtain ⟨i,v,mi,_,repr⟩ := fp.1 u mu
  have e := (pref i mi).trans (h.value_eq_of_entry fp mi ⟨u,mu,repr⟩)
  exact (h.ordered_iff.1 repr).symm ▸ e ▸ h.graphEntry_iff.1 (h.entry_value fq (nm i mi))

/-- Below every condition there is a condition whose range contains the given element. -/
theorem collapse_dense {X p x : M} (mp : r p (N.words X)) (mx : r x X) :
    ∃ q, r q (N.words X) ∧ (N.collapse X).Le q p ∧ r x (h.range q) := by
  obtain ⟨n,hn,fp⟩ := N.mem_words.1 mp
  obtain ⟨q,fq,pref,last⟩ := Word.snoc fp mx
  have mq := N.mem_words.2 ⟨_,N.succ hn,fq⟩
  exact ⟨q,mq,(N.collapse_le mp mq).2 (subset_of_prefix fp fq (fun _ mi => (h.mem_successor _ _).2 (Or.inr mi)) pref),
    (word_range fq).2 ⟨_,(h.mem_successor _ _).2 (Or.inl rfl),last⟩⟩

theorem range_mono {u v : M} (uv : SubsetOf r u v) : SubsetOf r (h.range u) (h.range v) := by
  intro y my
  obtain ⟨x,e⟩ := h.mem_range.1 my
  exact h.mem_range.2 ⟨x,h.graphEntry_iff.2 (uv _ (h.graphEntry_iff.1 e))⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
