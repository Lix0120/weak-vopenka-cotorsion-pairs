import WvpCpc.GBC.FiniteCardinality
import WvpCpc.GBC.WordInduction

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)

/-- An infinite set of exceptions contains an internal sequence of distinct exceptions. -/
theorem injection_of_not_finite {X : M} (inf : ¬∃ n, N.HasSize X n) :
    ∃ f, Injection h N.set X f := by
  classical
  let C := {p | r (h.second p) X ∧ ¬r (h.second p) (h.range (h.first p))}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const X))
    (h.class_neg (h.classMap_second.membership h (h.classMap_first.comp h h.classMap_range)))
  obtain ⟨pick,cp,pick_spec⟩ := h.choiceMap cc
  have rel (s y : M) : Rel r C s y ↔ r y X ∧ ¬r y (h.range s) := by simp [C,h.rel_iff]
  obtain ⟨g,cg,rec⟩ := ModelOps.ordinal_recursion h cp
  have fresh (n : M) (hn : r n N.set) : r (g n) X ∧ ∀ m, r m n → g n ≠ g m := by
    obtain ⟨s,B,fs,ev,e⟩ := rec n (Model.ordinal_mem N.ordinal hn)
    have missing : ∃ x, r x X ∧ ¬r x (h.range s) := by
      by_contra! all
      exact inf ⟨_,N.hasSize_of_subset_word (N.mem_words.2 ⟨n,hn,fs⟩) all⟩
    obtain ⟨x,hx⟩ := missing
    obtain ⟨mem,new⟩ := (rel s _).1 (pick_spec s ⟨x,(rel s x).2 hx⟩)
    refine ⟨e.symm ▸ mem,fun m hm eq => new ((word_range fs).2 ⟨m,hm,?_⟩)⟩
    exact (ev m hm).trans (eq.symm.trans e)
  obtain ⟨_,f,ff,ev,_⟩ := cg.onSet h N.set
  refine ⟨f,h.IsFunction_of_values ff (fun n hn => (ev n hn).symm ▸ (fresh n hn).1),?_⟩
  intro n hn m hm eq
  rw [ev n hn,ev m hm] at eq
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hn) (Model.ordinal_mem N.ordinal hm) with lt | e | gt
  · exact ((fresh m hm).2 n lt eq.symm).elim
  · exact e
  · exact ((fresh n hn).2 m gt eq).elim

private theorem max_mem {a b : M} (ha : r a N.set) (hb : r b N.set) : r (h.unionPair a b) N.set := by
  have eq {x y : M} (xy : SubsetOf r x y) : h.unionPair x y = y :=
    h.extensional _ _ (fun t => h.mem_unionPair.trans ⟨fun m => m.elim (xy t) id,Or.inr⟩)
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal ha) (Model.ordinal_mem N.ordinal hb) with lt | e | gt
  · rw [eq ((Model.ordinal_mem N.ordinal hb).1 a lt)]
    exact hb
  · rw [e,eq (fun _ m => m)]
    exact hb
  · have inc := (Model.ordinal_mem N.ordinal ha).1 b gt
    have eql := h.extensional (h.unionPair a b) a (fun t => h.mem_unionPair.trans
      ⟨fun m => m.elim id (inc t),Or.inl⟩)
    exact eql.symm ▸ ha

/-- The supremum of a finite set of natural numbers is a natural number, including sup ∅ = 0. -/
theorem finite_sup_mem {X n : M} (small : N.HasSize X n) (sub : SubsetOf r X N.set) :
    r (h.unionSet X) N.set := by
  let P := {w | r (h.unionSet (h.range w)) N.set}
  have cP : P ∈ classes := (h.classMap_range.comp h h.classMap_unionSet).membership h (h.classMap_const _)
  obtain ⟨hn,w,_,s⟩ := small
  have fw := Model.IsFunction_mono s.func sub
  have rng : h.range w = X := h.extensional _ _ (fun x => (word_range s.func).trans
    ⟨fun ⟨i,hi,e⟩ => e ▸ h.value_mem s.func hi,s.onto x⟩)
  rw [← rng]
  refine N.word_induction (I := N.set) cP (fun w fw => ?_) (fun n _ w fw ih => ?_) (N.mem_words.2 ⟨_,hn,fw⟩)
  · have e : h.unionSet (h.range w) = h.emptySet := h.extensional _ _ (fun x =>
      ⟨fun hx => by
        obtain ⟨y,hy,_⟩ := (h.mem_unionSet _ _).1 hx
        obtain ⟨t,ht,_⟩ := (word_range fw).1 hy
        exact (h.not_mem_empty t ht).elim,fun he => (h.not_mem_empty x he).elim⟩)
    change r (h.unionSet (h.range w)) N.set
    rw [e]
    exact N.zero_mem
  · have e : h.unionSet (h.range w) = h.unionPair (h.unionSet (h.range (h.restrict w n))) (h.value w n) := by
      apply h.extensional
      intro x
      rw [h.mem_unionSet,h.mem_unionPair,h.mem_unionSet]
      constructor
      · rintro ⟨y,hy,xy⟩
        rcases (restrict_range_succ fw).1 hy with rfl | m
        · exact Or.inr xy
        · exact Or.inl ⟨y,m,xy⟩
      · rintro (⟨y,hy,xy⟩ | xy)
        · exact ⟨y,(restrict_range_succ fw).2 (Or.inr hy),xy⟩
        · exact ⟨_,(restrict_range_succ fw).2 (Or.inl rfl),xy⟩
    change r (h.unionSet (h.range w)) N.set
    rw [e]
    exact max_mem N ih (h.value_mem fw ((h.mem_successor _ _).2 (Or.inl rfl)))

private theorem sup_subset {X Y Z : M} (sub : ∀ n, r n X → r n Y ∨ r n Z) :
    SubsetOf r (h.unionSet X) (h.unionPair (h.unionSet Y) (h.unionSet Z)) := by
  intro n hn
  obtain ⟨t,ht,nt⟩ := (h.mem_unionSet _ _).1 hn
  exact h.mem_unionPair.2 ((sub t ht).elim (fun m => Or.inl ((h.mem_unionSet _ _).2 ⟨t,m,nt⟩))
    (fun m => Or.inr ((h.mem_unionSet _ _).2 ⟨t,m,nt⟩)))

/-- The coloring c(A,B) = max({0} ∪ F(A,B)) from the splitting claim of §2.
An inclusion of natural ordinals expresses ≤ and their union expresses max. -/
theorem discrepancy_coloring {D : M} (F : M → M → M)
    (cF : h.ClassMap (fun p => F (h.first p) (h.second p)))
    (finite : ∀ A, r A D → ∀ B, r B D → ∃ n, N.HasSize (F A B) n)
    (nat : ∀ A, r A D → ∀ B, r B D → SubsetOf r (F A B) N.set)
    (triangle : ∀ A, r A D → ∀ B, r B D → ∀ C, r C D → SubsetOf r A B → SubsetOf r B C →
      ∀ n, ¬r n (F B C) → (r n (F A B) ↔ r n (F A C))) :
    ∃ c, IsFunction r (h.product D D) N.set c ∧
      (∀ A, r A D → ∀ B, r B D → h.value c (h.opair A B) = h.unionSet (F A B)) ∧
      (∀ A, r A D → ∀ B, r B D → ∀ C, r C D → SubsetOf r A B → SubsetOf r B C →
        let val (U V : M) := h.value c (h.opair U V)
        SubsetOf r (val A C) (h.unionPair (val A B) (val B C)) ∧
        SubsetOf r (val A B) (h.unionPair (val A C) (val B C))) ∧
      ∀ A, r A D → ∀ B, r B D → ∀ m n, SubsetOf r (h.value c (h.opair A B)) m → r m n → ¬r n (F A B) := by
  classical
  obtain ⟨_,c,fc,ev,_⟩ := (cF.comp h h.classMap_unionSet).onSet h (h.product D D)
  have value (A : M) (ha : r A D) (B : M) (hb : r B D) : h.value c (h.opair A B) = h.unionSet (F A B) := by
    simpa only [Function.comp_apply,h.first_pair,h.second_pair] using ev (h.opair A B) (h.pair_mem_product.2 ⟨ha,hb⟩)
  refine ⟨c,h.IsFunction_of_values fc (fun p hp => ?_),value,?_,?_⟩
  · obtain ⟨A,ha,B,hb,rfl⟩ := h.mem_product.1 hp
    obtain ⟨n,hn⟩ := finite A ha B hb
    exact (value A ha B hb).symm ▸ N.finite_sup_mem hn (nat A ha B hb)
  · intro A ha B hb C hc ab bc
    dsimp only
    rw [value A ha B hb,value B hb C hc,value A ha C hc]
    have t := triangle A ha B hb C hc ab bc
    exact ⟨sup_subset (fun n m => or_iff_not_imp_right.2 (fun v => (t n v).2 m)),
      sup_subset (fun n m => or_iff_not_imp_right.2 (fun v => (t n v).1 m))⟩
  · intro A ha B hb m n bound mn mem
    rw [value A ha B hb] at bound
    exact h.mem_irrefl m (bound m ((h.mem_unionSet _ _).2 ⟨n,mem,mn⟩))

end Cotorsion.GBC.Wilson.NaturalNumbers
