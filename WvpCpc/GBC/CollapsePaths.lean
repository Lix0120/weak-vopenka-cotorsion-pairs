import WvpCpc.GBC.WordPaths

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

/-- Dependent choices on the finite conditions of Coll(ω,X). At each extension the state
extends the old state and its domain contains the requested vertex. -/
theorem collapse_path (X : M) {start : M} {good : M → Prop} (cg : {s | good s} ∈ classes) (gs : good start)
    {domain : M → M} (cd : h.ClassMap domain) {Extends : M → M → Prop}
    (ce : ∀ {s t : M → M}, h.ClassMap s → h.ClassMap t → {p | Extends (s p) (t p)} ∈ classes)
    (refl : ∀ s, good s → Extends s s)
    (trans : ∀ s t u, good s → good t → good u → Extends s t → Extends t u → Extends s u)
    (grow : ∀ s t, good s → good t → Extends s t → SubsetOf r (domain s) (domain t))
    (next : ∀ s, good s → ∀ x, r x X → ∃ t, good t ∧ Extends s t ∧ r x (domain t)) :
    ∃ f : M → M, h.ClassMap f ∧ f h.emptySet=start ∧ (∀ p, r p (N.words X) → good (f p)) ∧
      (∀ p, r p (N.words X) → SubsetOf r (h.range p) (domain (f p))) ∧
      ∀ p, r p (N.words X) → ∀ q, r q (N.words X) → SubsetOf r p q → Extends (f p) (f q) := by
  let C := {u | good (h.second u) ∧ Extends (h.first (h.first u)) (h.second u) ∧ r (h.second (h.first u)) (domain (h.second u))}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.preimage h cg)
    (h.class_conj (ce (h.classMap_first.comp h h.classMap_first) h.classMap_second)
      ((h.classMap_first.comp h h.classMap_second).membership h (h.classMap_second.comp h cd)))
  obtain ⟨choose,ct,pick⟩ := h.choiceMap cc
  let step (s x : M) := choose (h.opair s x)
  have rel (s x t : M) : Rel r C (h.opair s x) t ↔ good t ∧ Extends s t ∧ r x (domain t) := by simp [C,h.rel_iff]
  have advance (s : M) (ms : good s) (x : M) (mx : r x X) : good (step s x) ∧ Extends s (step s x) ∧ r x (domain (step s x)) := by
    obtain ⟨t,v⟩ := next s ms x mx
    exact (rel _ _ _).1 (pick _ ⟨t,(rel _ _ _).2 v⟩)
  obtain ⟨f,cf,base,succ⟩ := N.word_fold X start (next := step) (fun cs cx => (cs.pair h cx).comp h ct)
  let I := {p | good (f p) ∧ SubsetOf r (h.range p) (domain (f p))}
  have ci : I ∈ classes := h.class_conj (cf.preimage h cg) (h.subset_class h.classMap_range (cf.comp h cd))
  have inv (p : M) (mp : r p (N.words X)) : p ∈ I := by
    apply N.word_induction ci _ _ mp
    · intro w fw
      refine ⟨base w fw ▸ gs,fun x mx => ?_⟩
      obtain ⟨i,mi,_⟩ := (word_range fw).1 mx
      exact (h.not_mem_empty i mi).elim
    · intro n mn w fw ih
      obtain ⟨g,covers⟩ := ih
      have last := h.value_mem fw ((h.mem_successor _ _).2 (Or.inl rfl))
      obtain ⟨g',e,v⟩ := advance _ g _ last
      change good (f w) ∧ SubsetOf r (h.range w) (domain (f w))
      rw [succ n mn w fw]
      exact ⟨g',fun x mx => ((NaturalNumbers.restrict_range_succ fw).1 mx).elim (fun eq => eq ▸ v) (fun m => grow _ _ g g' e x (covers x m))⟩
  have empty : IsFunction r h.emptySet X h.emptySet := ⟨fun _ m => (h.not_mem_empty _ m).elim,fun _ m => (h.not_mem_empty _ m).elim⟩
  refine ⟨f,cf,base _ empty,fun p mp => (inv p mp).1,fun p mp => (inv p mp).2,?_⟩
  let R (p q : M) := r p (N.words X) ∧ r q (N.words X) ∧ Extends (f p) (f q)
  have cR {p q : M → M} (cp : h.ClassMap p) (cq : h.ClassMap q) : {u | R (p u) (q u)} ∈ classes :=
    h.class_conj (cp.membership h (h.classMap_const _)) (h.class_conj (cq.membership h (h.classMap_const _)) (ce (cp.comp h cf) (cq.comp h cf)))
  intro p mp q mq pq
  have e : R p q := by
    apply N.prefix_induction X (fun cp cq => cR cp cq) (fun w mw => ⟨mw,mw,refl _ (inv w mw).1⟩) _ _ mp mq pq
    · rintro a b c ⟨ma,mb,ab⟩ ⟨_,mc,bc⟩
      exact ⟨ma,mc,trans _ _ _ (inv a ma).1 (inv b mb).1 (inv c mc).1 ab bc⟩
    · intro n mn w fw
      have inOld := N.mem_words.2 ⟨n,mn,h.restrict_function (f := w) (fun i mi => h.value_mem fw ((h.mem_successor _ _).2 (Or.inr mi)))⟩
      refine ⟨inOld,N.mem_words.2 ⟨_,N.succ mn,fw⟩,?_⟩
      rw [succ n mn w fw]
      exact (advance _ (inv _ inOld).1 _ (h.value_mem fw ((h.mem_successor _ _).2 (Or.inl rfl)))).2.1
  exact e.2.2

end
end Cotorsion.GBC.Wilson.NaturalNumbers
