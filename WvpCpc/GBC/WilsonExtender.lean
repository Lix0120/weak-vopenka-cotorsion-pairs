import WvpCpc.GBC.WilsonStageRestrictions

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

structure FilterOn (h : Model r classes) (I F : M) : Prop where
  sets : ∀ A, r A F → SubsetOf r A I
  univ : r I F
  proper : ¬ r h.emptySet F
  mono : ∀ A, r A F → ∀ B, SubsetOf r A B → SubsetOf r B I → r B F
  inter : ∀ A, r A F → ∀ B, r B F → r (h.interSet A B) F

structure UltraOn (h : Model r classes) (I U : M) extends FilterOn h I U : Prop where
  decide : ∀ A, SubsetOf r A I → r A U ∨ r (h.diffSet I A) U

theorem FilterOn.nonempty {I F A : M} (F₀ : FilterOn h I F) (ha : r A F) : ∃ x, r x A := by
  by_contra! e
  have eqn := h.extensional A h.emptySet (fun a => iff_of_false (e a) (h.not_mem_empty a))
  exact F₀.proper (eqn ▸ ha)

namespace PowerHom
variable {N : NaturalNumbers h} {X Y C D f : M} (q : PowerHom h N X Y C D f)
noncomputable section
include q

theorem map_mono {A B : M} (ab : SubsetOf r A B) (bx : SubsetOf r B (N.words X)) :
    SubsetOf r (h.value f A) (h.value f B) := by
  have eqn := h.extensional (h.interSet A B) A (fun z => h.mem_interSet.trans ⟨And.left,fun hz => ⟨hz,ab z hz⟩⟩)
  have e := q.inter A (fun z hz => bx z (ab z hz)) B bx
  rw [eqn] at e
  exact fun z hz => (h.mem_interSet.1 (e ▸ hz)).2

theorem map_empty : h.value f h.emptySet = h.emptySet := by
  let T := N.words X
  have same := h.extensional (h.interSet T (h.diffSet T T)) h.emptySet (fun z => by simp)
  have e := q.inter T (fun _ a => a) (h.diffSet T T) (fun _ ht => (h.mem_diffSet.1 ht).1)
  rw [same,q.compl T (fun _ a => a)] at e
  apply h.extensional
  intro z
  rw [e,h.mem_interSet,h.mem_diffSet]
  simp
  exact fun a _ => a

omit q in
private def fiberTest (f : M) : Set M := {p | r (h.first p) (h.value f (h.second p))}
omit q in
private theorem fiberTest_class (f : M) : fiberTest (h:=h) f ∈ classes :=
  h.classMap_first.membership h ((h.classMap_const f).apply h h.classMap_second)

/-- Wilson's ultrafilter on the tuples of length n indexed by b. -/
def fiber (n b : M) : M := h.classSection (fiberTest_class (h:=h) f) b (h.powerSet (h.functions n X))

omit q in
theorem mem_fiber {n b A : M} : r A (fiber (h:=h) (X:=X) (f:=f) n b) ↔
    SubsetOf r A (h.functions n X) ∧ r b (h.value f A) := by simp [fiber,h.mem_classSection,fiberTest]

theorem fiber_ultra {n b : M} (hn : r n N.set) (fb : IsFunction r n Y b) :
    UltraOn h (h.functions n X) (fiber (h:=h) (X:=X) (f:=f) n b) := by
  let L := h.functions n X
  have sx : SubsetOf r L (N.words X) := N.level_sub_words hn
  have bylevel := h.mem_functions.2 fb
  have byword := N.mem_words.2 ⟨n,hn,fb⟩
  refine ⟨⟨fun A ha => (mem_fiber.1 ha).1,mem_fiber.2 ⟨fun _ ht => ht,?_⟩,
    fun ha => h.not_mem_empty b (q.map_empty ▸ (mem_fiber.1 ha).2),?_,?_⟩,?_⟩
  · simpa only [q.level n hn] using bylevel
  · intro A ha B ab bl
    exact mem_fiber.2 ⟨bl,q.map_mono ab (fun z hz => sx z (bl z hz)) b (mem_fiber.1 ha).2⟩
  · intro A ha B hb
    obtain ⟨al,am⟩ := mem_fiber.1 ha
    obtain ⟨bl,bm⟩ := mem_fiber.1 hb
    refine mem_fiber.2 ⟨fun _ hz => al _ (h.mem_interSet.1 hz).1,?_⟩
    rw [q.inter A (fun z hz => sx _ (al z hz)) B (fun z hz => sx _ (bl z hz))]
    exact h.mem_interSet.2 ⟨am,bm⟩
  · intro A al
    by_cases am : r b (h.value f A)
    · exact Or.inl (mem_fiber.2 ⟨al,am⟩)
    · refine Or.inr (mem_fiber.2 ⟨fun _ hz => (h.mem_diffSet.1 hz).1,?_⟩)
      have e := h.extensional (h.diffSet L A) (h.interSet L (h.diffSet (N.words X) A)) (fun z => by
        simp only [h.mem_interSet,h.mem_diffSet]
        exact ⟨fun ⟨s,t⟩ => ⟨s,sx _ s,t⟩,fun ⟨s,_,t⟩ => ⟨s,t⟩⟩)
      change r b (h.value f (h.diffSet L A))
      rw [e,q.inter _ sx _ (fun _ hz => (h.mem_diffSet.1 hz).1),q.compl _ (fun z hz => sx _ (al z hz))]
      exact h.mem_interSet.2 ⟨q.level n hn ▸ bylevel,h.mem_diffSet.2 ⟨byword,am⟩⟩

theorem fiber_coherence {n m b π A : M} (hn : r n N.set) (hm : r m N.set) (fb : IsFunction r n Y b)
    (p : IsFunction r m n π) (a : SubsetOf r A (h.functions m X)) :
    r (Word.pull h X n π A) (fiber (h:=h) (X:=X) (f:=f) n b) ↔
    r A (fiber (h:=h) (X:=X) (f:=f) m (h.compose π b)) := by
  rw [mem_fiber (h:=h),mem_fiber (h:=h),q.pull n hn m hm π p A a,Word.mem_pull h]
  refine ⟨fun ht => ⟨a,ht.2.2⟩,fun ht => ⟨?_,fb,ht.2⟩⟩
  exact fun _ hz => h.mem_functions.2 ((Word.mem_pull h).1 hz).1

end
end PowerHom
end Cotorsion.GBC.Wilson
