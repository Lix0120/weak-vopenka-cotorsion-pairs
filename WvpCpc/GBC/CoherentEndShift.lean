import WvpCpc.GBC.CoherentEndCoproduct

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

structure Shift (h : Model r classes) (I : M) where
  head : M
  head_mem : r head I
  next : M → M
  prev : M → M
  next_class : h.ClassMap next
  prev_class : h.ClassMap prev
  next_mem : ∀ i, r i I → r (next i) I
  prev_mem : ∀ i, r i I → r (prev i) I
  next_ne : ∀ i, r i I → next i≠head
  prev_next : ∀ i, r i I → prev (next i)=i
  next_prev : ∀ i, r i I → i≠head → next (prev i)=i

theorem shift_exists (N : NaturalNumbers h) {I f : M} (F : Injection h N.set I f) : Nonempty (Shift h I) := by
  let S := h.range f
  let e := h.value f
  have mem {i : M} : r i S ↔ ∃ n, r n N.set ∧ e n=i := FreeModule.word_range F.func
  have ii (n : M) (mn : r n N.set) : r (e n) S := mem.2 ⟨n,mn,rfl⟩
  have ee := (h.classMap_const f).apply h h.classMap_second
  obtain ⟨_,g,_,v⟩ := h.equation_table (h.classMap_const N.set) ee h.classMap_first S (fun i mi=>by
    obtain ⟨n,mn,en⟩ := mem.1 mi
    exact ⟨n,mn,by simpa only [h.first_pair,h.second_pair] using en⟩)
  let t := h.value g
  have ev {i : M} (mi : r i S) : r (t i) N.set ∧ e (t i)=i := by simpa only [h.first_pair,h.second_pair] using v i mi
  have te {n : M} (mn : r n N.set) : t (e n)=n := F.inj _ (ev (ii _ mn)).1 _ mn (ev (ii _ mn)).2
  have enum {n : M} (mn : r n N.set) (nz : n≠h.emptySet) : r (h.unionSet n) N.set ∧ h.successor (h.unionSet n)=n := by
    let K := {a | a=h.emptySet ∨ r (h.unionSet a) N.set ∧ h.successor (h.unionSet a)=a}
    have cz := h.classMap_id.equalizer h (h.classMap_const h.emptySet)
    have cpair := h.class_conj (h.classMap_unionSet.membership h (h.classMap_const N.set)) ((h.classMap_unionSet.comp h h.classMap_successor).equalizer h h.classMap_id)
    have ck : K ∈ classes := by
      convert h.class_neg (h.class_conj (h.class_neg cz) (h.class_neg cpair)) using 1
      ext n
      change (n=h.emptySet ∨ _) ↔ ¬(¬n=h.emptySet ∧ ¬(r (h.unionSet n) N.set ∧ h.successor (h.unionSet n)=n))
      tauto
    exact (N.induction_class ck (.inl rfl) (fun n nn _ => .inr (by simpa only [h.union_successor (Model.ordinal_mem N.ordinal nn)] using (show r n N.set ∧ h.successor n=h.successor n from ⟨nn,rfl⟩))) n mn).resolve_left nz
  let next (i : M) := if r i S then e (h.successor (t i)) else i
  let prev (i : M) := if r i S then e (h.unionSet (t i)) else i
  have ct := (h.classMap_const g).apply h h.classMap_id
  have ce := (h.classMap_const f).apply h h.classMap_id
  have test := h.classMap_id.membership h (h.classMap_const S)
  have cn : h.ClassMap next := Model.ClassMap.ite h test ((ct.comp h h.classMap_successor).comp h ce) h.classMap_id
  have cp : h.ClassMap prev := Model.ClassMap.ite h test ((ct.comp h h.classMap_unionSet).comp h ce) h.classMap_id
  have ue : h.unionSet h.emptySet=h.emptySet := h.extensional _ _ (fun x => iff_of_false (fun m => by obtain ⟨y,my,_⟩ := (h.mem_unionSet _ _).1 m; exact h.not_mem_empty y my) (h.not_mem_empty x))
  have hn : r (e h.emptySet) I := h.value_mem F.func N.zero
  have np {n : M} (mn : r n N.set) : next (e n)=e (h.successor n) := by simp only [next,if_pos (ii n mn),te mn]
  have pn {n : M} (mn : r n N.set) : prev (e (h.successor n))=e n := by simp only [prev,if_pos (ii _ (N.succ mn)),te (N.succ mn),h.union_successor (Model.ordinal_mem N.ordinal mn)]
  have ne0 {n : M} (mn : r n N.set) : e (h.successor n)≠e h.emptySet :=
    fun eq => h.successor_ne_empty _ (F.inj _ (N.succ mn) _ N.zero eq)
  refine ⟨⟨e h.emptySet,hn,next,prev,cn,cp,?_,?_,?_,?_,?_⟩⟩
  · intro i mi; by_cases ins : r i S
    · obtain ⟨n,mn,rfl⟩ := mem.1 ins
      exact (np mn).symm ▸ h.value_mem F.func (N.succ mn)
    · simpa only [next,if_neg ins] using mi
  · intro i mi; by_cases ins : r i S
    · obtain ⟨n,mn,rfl⟩ := mem.1 ins
      by_cases nz : n=h.emptySet
      · subst n; simpa only [prev,if_pos (ii _ N.zero),te N.zero,ue] using hn
      · simpa only [prev,if_pos (ii _ mn),te mn] using h.value_mem F.func (enum mn nz).1
    · simpa only [prev,if_neg ins] using mi
  · intro i _; by_cases ins : r i S
    · obtain ⟨n,mn,rfl⟩ := mem.1 ins
      exact fun eq => ne0 mn ((np mn).symm.trans eq)
    · exact fun eq => ins ((show i=e h.emptySet from (show next i=i by simp [next,ins]).symm.trans eq).symm ▸ ii _ N.zero)
  · intro i _; by_cases ins : r i S
    · obtain ⟨n,mn,rfl⟩ := mem.1 ins
      rw [np mn,pn mn]
    · simp only [next,prev,if_neg ins]
  · intro i _ ne; by_cases ins : r i S
    · obtain ⟨n,mn,rfl⟩ := mem.1 ins
      obtain ⟨m,eq⟩ := enum mn (fun p => ne (congrArg e p))
      conv_lhs => rw [← eq,pn m,np m]
      rw [eq]
    · simp only [next,prev,if_neg ins]

end
end Cotorsion.GBC.InternalModule.CoherentEnd
