import WvpCpc.GBC.TowerStages

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

def Initial (r : M → M → Prop) (G : Set M) (a s : M) := ∀ p, r p s ↔ p ∈ G ∧ InDomain r a p

namespace Elementary
variable {k n : ℕ}
def initial (G : Fin k) (a s : Fin n) : Elementary k n := .all ((Elementary.mem 0 s.succ).iff ((Elementary.pred G 0).conj (inDomain a.succ 0)))
@[simp] theorem realize_initial (K : Fin k → Set M) (v : Fin n → M) (G : Fin k) (a s : Fin n) :
    (initial G a s).realize r K v ↔ Initial r (K G) (v a) (v s) := by simp [initial,Initial,realize,Set.mem_def]
end Elementary

namespace Model
include h in
private theorem failedChoices_mem {G F : Set M} (hG : G ∈ classes) (hF : F ∈ classes) :
    {a | OrdinalIn r a ∧ ∃ s, Initial r G a s ∧ ∃ y, Rel r G a y ∧ ¬ Rel r F s y} ∈ classes := by
  let p : Elementary 2 1 := (Elementary.ordinal 0).conj (.ex ((Elementary.initial 0 1 0).conj
    (.ex ((Elementary.relation 0 (Fin.succ (Fin.succ 0)) 0).conj (.neg (.relation 1 1 0))))))
  let K := ![G,F]
  have H := h.comprehension p K (fun i => by fin_cases i <;> first | exact hG | exact hF) Fin.elim0
  have eqv : p.classOf r K Fin.elim0 = {a | OrdinalIn r a ∧ ∃ s, Initial r G a s ∧ ∃ y, Rel r G a y ∧ ¬Rel r F s y} := by
    ext a
    simp only [p,K,Elementary.classOf,Set.mem_setOf_eq,Elementary.realize_conj,Elementary.realize_ordinal,Elementary.realize_ex,
      Elementary.realize_initial,Elementary.realize_relation,Elementary.realize_neg]
    rfl
  exact eqv ▸ H

theorem initial_restricts {G : Set M} {a i s t : M} (ha : OrdinalIn r a) (hi : r i a)
    (hs : Initial r G a s) (ht : Initial r G i t) : Restricts r s i t := by
  intro p
  rw [ht,hs]
  constructor
  · rintro ⟨hp,ind⟩
    obtain ⟨j,hj,y,e⟩ := ind
    exact ⟨⟨hp,j,ha.1 _ hi _ hj,y,e⟩,j,hj,y,e⟩
  · exact fun ⟨⟨hp,_⟩,e⟩ => ⟨hp,e⟩

include h in
/-- Dependent choice along Ord when each valid set history has a next value. -/
theorem dependent_recursion {F : Set M} (hF : F ∈ classes)
    (next : ∀ a, OrdinalIn r a → ∀ s, History r F a s → ∃ y, Rel r F s y) :
    ∃ G ∈ classes, (∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p) ∧
      ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧ ∃ s, Initial r G a s ∧ History r F a s ∧ ∀ y, Rel r G a y → Rel r F s y := by
  classical
  obtain ⟨f,hf,ef⟩ := h.choiceMap hF
  obtain ⟨G,hG,dom,rec⟩ := hf.recursion h
  let Bad : Set M := {a | OrdinalIn r a ∧ ∃ s, Initial r G a s ∧ ∃ y, Rel r G a y ∧ ¬ Rel r F s y}
  have hist (a : M) (ha : OrdinalIn r a) (s : M) (hs : Initial r G a s) (ih : ∀ i, r i a → i ∉ Bad) : History r F a s := by
    refine ⟨fun p hp => ((hs p).1 hp).2,fun i hi => ?_,fun i hi y ey => ?_⟩
    · obtain ⟨y,ey,uy⟩ := (rec i (ordinal_mem ha hi)).1
      exact ⟨y,(h.initial_entry hs _ _).2 ⟨ey,hi⟩,fun t et => uy t ((h.initial_entry hs _ _).1 et).1⟩
    · obtain ⟨_,t,ht,_⟩ := rec i (ordinal_mem ha hi)
      refine ⟨t,initial_restricts ha hi hs ht,?_⟩
      by_contra fail
      exact ih i hi ⟨ordinal_mem ha hi,t,ht,y,((h.initial_entry hs _ _).1 ey).1,fail⟩
  have none (a : M) : a ∉ Bad := by
    intro H
    obtain ⟨b,⟨hb,s,hs,y,ey,fail⟩,mini⟩ := h.class_foundation (h.failedChoices_mem hG hF) ⟨a,H⟩
    obtain ⟨_,t,ht,et⟩ := rec b hb
    have eqv : t = s := h.extensional _ _ (fun p => (ht p).trans (hs p).symm)
    subst t
    have he := ef s (next b hb s (hist b hb s hs (fun i hi => mini i hi)))
    exact fail (((et y).1 ey) ▸ he)
  refine ⟨G,hG,dom,fun a ha => ?_⟩
  obtain ⟨u,s,hs,es⟩ := rec a ha
  exact ⟨u,s,hs,hist a ha s hs (fun i _ => none i),fun y ey => by
    by_contra fail
    exact none a ⟨ha,s,hs,y,ey,fail⟩⟩

end Model
end Cotorsion.GBC
