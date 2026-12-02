import WvpCpc.GBC.WilsonPowerStructure

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace NaturalNumbers
variable (N : NaturalNumbers h)
noncomputable section

theorem words_mono {X Y : M} (sub : SubsetOf r Y X) : SubsetOf r (N.words Y) (N.words X) := by
  intro w hw
  obtain ⟨n,hn,f⟩ := N.mem_words.1 hw
  exact N.mem_words.2 ⟨n,hn,h.IsFunction_of_values f (fun x hx => sub _ (h.value_mem f hx))⟩

theorem level_sub_words {n X : M} (hn : r n N.set) : SubsetOf r (h.functions n X) (N.words X) :=
  fun _ f => N.mem_words.2 ⟨n,hn,h.mem_functions.1 f⟩

theorem word_of_domain {n X Y w : M} (fn : IsFunction r n X w) (wy : r w (N.words Y)) : IsFunction r n Y w :=
  h.domain_of_function fn ▸ (N.word_domain wy).2

theorem words_inter (C Y : M) : N.words (h.interSet C Y) = h.interSet (N.words C) (N.words Y) := by
  apply h.extensional
  intro w
  rw [h.mem_interSet]
  constructor
  · exact fun m => ⟨N.words_mono (fun _ hy => (h.mem_interSet.1 hy).1) _ m,N.words_mono (fun _ hy => (h.mem_interSet.1 hy).2) _ m⟩
  · rintro ⟨cm,ym⟩
    obtain ⟨n,hn,cf⟩ := N.mem_words.1 cm
    have yf := N.word_of_domain cf ym
    exact N.mem_words.2 ⟨n,hn,h.IsFunction_of_values cf (fun i hi => h.mem_interSet.2 ⟨h.value_mem cf hi,h.value_mem yf hi⟩)⟩

private def intersectionAt (z : M) := h.interSet (h.second z) (h.first z)
private theorem intersection_class : h.ClassMap (intersectionAt (h:=h)) := h.classMap_interSet h.classMap_second h.classMap_first
def restriction (X Y : M) := h.table intersectionAt intersection_class (N.words Y) (h.powerSet (N.words X))
theorem restriction_value {X Y A : M} (sub : SubsetOf r A (N.words X)) : h.value (N.restriction X Y) A = h.interSet A (N.words Y) := by
  simp [restriction,h.table_val _ _ _ _ ((h.mem_powerSet _ _).2 sub),intersectionAt]

theorem restriction_hom {X Y C : M} (sub : SubsetOf r Y X) (tr : TransitiveSet r Y) (cX : SubsetOf r C X) :
    PowerHom h N X Y C (h.interSet C Y) (N.restriction X Y) := by
  have wy := N.words_mono sub
  obtain ⟨_,func,_⟩ := h.table_function intersection_class (N.words Y) (h.powerSet (N.words X))
  have mc {A s : M} (asub : SubsetOf r A (N.words X)) : r s (h.value (N.restriction X Y) A) ↔ r s A ∧ r s (N.words Y) := by
    rw [N.restriction_value asub,h.mem_interSet]
  refine ⟨h.IsFunction_of_values func (fun A ha => (h.mem_powerSet _ _).2 (fun s hs => ((mc ((h.mem_powerSet _ _).1 ha)).1 hs).2)),?_,?_,?_,?_,?_,?_,?_⟩
  · intro A a B b
    have meet : SubsetOf r (h.interSet A B) (N.words X) := fun z hz => a _ (h.mem_interSet.1 hz).1
    apply h.extensional
    intro z
    rw [mc meet,h.mem_interSet,h.mem_interSet,mc a,mc b]
    tauto
  · intro A a
    have d : SubsetOf r (h.diffSet (N.words X) A) (N.words X) := fun z hz => (h.mem_diffSet.1 hz).1
    apply h.extensional
    intro z
    rw [mc d,h.mem_diffSet,h.mem_diffSet,mc a]
    exact ⟨fun ⟨⟨_,n⟩,m⟩ => ⟨m,fun ⟨s,_⟩ => n s⟩,fun ⟨m,n⟩ => ⟨⟨wy _ m,fun s => n ⟨s,m⟩⟩,m⟩⟩
  · intro n hn
    apply h.extensional
    intro z
    rw [mc (N.level_sub_words hn),h.mem_functions,h.mem_functions]
    exact ⟨fun ⟨f,m⟩ => N.word_of_domain f m,fun f => ⟨h.IsFunction_of_values f (fun i hi => sub _ (h.value_mem f hi)),N.mem_words.2 ⟨n,hn,f⟩⟩⟩
  · intro n hn m hm π q A small
    have a : SubsetOf r A (N.words X) := fun z hz => N.level_sub_words hm _ (small _ hz)
    have b : SubsetOf r (Word.pull h X n π A) (N.words X) := fun z hz => N.mem_words.2 ⟨n,hn,((Word.mem_pull h).1 hz).1⟩
    apply h.extensional
    intro s
    rw [mc b,Word.mem_pull h,Word.mem_pull h,mc a]
    constructor
    · rintro ⟨⟨f,fs⟩,sy⟩
      have g := N.word_of_domain f sy
      exact ⟨g,fs,N.mem_words.2 ⟨m,hm,h.compose_function q g⟩⟩
    · rintro ⟨g,fs,_⟩
      exact ⟨⟨h.IsFunction_of_values g (fun i hi => sub _ (h.value_mem g hi)),fs⟩,N.mem_words.2 ⟨n,hn,g⟩⟩
  · intro n hn A small
    have sn := N.succ hn
    have a : SubsetOf r A (N.words X) := fun z hz => N.level_sub_words sn _ (small _ hz)
    have b : SubsetOf r (Word.bounded h X n A) (N.words X) := fun z hz => N.mem_words.2 ⟨_,sn,((Word.mem_bounded h).1 hz).1⟩
    apply h.extensional
    intro s
    rw [mc b,Word.mem_bounded h,Word.mem_bounded h]
    constructor
    · rintro ⟨⟨f,t,ta,pt,lt⟩,sy⟩
      have g := N.word_of_domain f sy
      refine ⟨g,t,(mc a).2 ⟨ta,N.mem_words.2 ⟨_,sn,h.IsFunction_of_values (h.mem_functions.1 (small _ ta)) (fun i hi => ?_)⟩⟩,pt,lt⟩
      rcases (h.mem_successor _ _).1 hi with rfl | ii
      · exact tr _ (h.value_mem g ((h.mem_successor _ _).2 (Or.inl rfl))) _ lt
      · exact pt i ii ▸ h.value_mem g hi
    · rintro ⟨g,t,ta,pt,lt⟩
      exact ⟨⟨h.IsFunction_of_values g (fun i hi => sub _ (h.value_mem g hi)),t,((mc a).1 ta).1,pt,lt⟩,N.mem_words.2 ⟨_,sn,g⟩⟩
  · intro A a wf
    exact Word.wf_mono h (fun _ hs => ((mc a).1 hs).1) wf
  · rw [N.restriction_value (N.words_mono cX),N.words_inter]

end
end NaturalNumbers
end Cotorsion.GBC.Wilson
