import WvpCpc.GBC.FirstUncountable

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

/-- Iteration of a countable closure operation along ω₁. Every countable subset
of the union is in one stage. -/
theorem countable_hull (start : M) {step : M → M} (cs : h.ClassMap step)
    (extensive : ∀ K, SubsetOf r K (step K))
    (small : ∀ K, CardLE h K N.set → CardLE h (step K) N.set) :
    ∃ H, r start H ∧ CardLE h H N.omegaOne ∧
      ∀ K, SubsetOf r K H → CardLE h K N.set →
        ∃ A, SubsetOf r K A ∧ CardLE h A N.set ∧ SubsetOf r (step A) H := by
  classical
  let seed := h.upair start start
  let prior (s : M) := h.unionPair seed (h.unionSet (h.range s))
  have cp : h.ClassMap prior := h.classMap_unionPair (h.classMap_const seed) (h.classMap_range.comp h h.classMap_unionSet)
  obtain ⟨g,cg,rec⟩ := ModelOps.ordinal_recursion h (cp.comp h cs)
  let before (i : M) := h.unionPair seed (h.unionSet (h.classImage cg i))
  have eqn {i : M} (oi : OrdinalIn r i) : g i = step (before i) := by
    obtain ⟨s,_,fs,ev,e⟩ := rec i oi
    have ran : h.range s=h.classImage cg i := by
      apply h.extensional
      intro x
      rw [InternalModule.FreeModule.word_range fs,h.mem_classImage]
      exact exists_congr (fun j => and_congr_right (fun mj => by rw [ev j mj]))
    simpa only [Function.comp_apply,prior,ran,before] using e
  have cincl : SubsetOf r N.set N.set := fun _ m => m
  have smallSeed := CardLE.singleton N cincl start
  have smallBefore {i : M} (mi : r i N.omegaOne) (ind : ∀ j, r j i → CardLE h (g j) N.set) :
      CardLE h (before i) N.set := CardLE.union_pair N N.ordinal cincl smallSeed
        (CardLE.indexed_union N cg N.ordinal cincl (N.countable_of_mem_omegaOne mi) ind)
  have count {i : M} (mi : r i N.omegaOne) : CardLE h (g i) N.set := by
    by_contra bad
    let F := {i | r i N.omegaOne ∧ ¬CardLE h (g i) N.set}
    have cf : F ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const _))
      (h.class_neg (CardLE.definable cg (h.classMap_const _)))
    obtain ⟨a,oa,⟨ma,no⟩,first⟩ := h.first_ordinal cf ⟨i,Model.ordinal_mem N.omegaOne_ordinal mi,mi,bad⟩
    apply no
    rw [eqn oa]
    exact small _ (smallBefore ma (fun j mj => by_contra (fun fail => first j mj ⟨N.omegaOne_ordinal.1 _ ma _ mj,fail⟩)))
  let H := h.unionSet (h.classImage cg N.omegaOne)
  have incl {i : M} (mi : r i N.omegaOne) : SubsetOf r (g i) H := fun _ mx =>
    (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cg _ _).2 ⟨i,mi,rfl⟩,mx⟩
  have startH : r start H := by
    apply incl N.omega_mem_omegaOne
    rw [eqn N.ordinal]
    exact extensive _ _ (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inl rfl))))
  have widen := CardLE.of_subset (h:=h) N.omega_subset_omegaOne
  refine ⟨H,startH,CardLE.indexed_union N cg N.omegaOne_ordinal N.omega_subset_omegaOne (CardLE.of_subset (fun _ m => m))
    (fun _ mi => (count mi).trans widen),?_⟩
  intro K sub size
  let P := {p | r (h.second p) N.omegaOne ∧ r (h.first p) (g (h.second p))}
  have cP : P ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    (h.classMap_first.membership h (h.classMap_second.comp h cg))
  obtain ⟨a,ca,pick⟩ := h.choiceMap cP
  have rel (x j : M) : Rel r P x j ↔ r j N.omegaOne ∧ r x (g j) := by simp [P,h.rel_iff]
  have index {x : M} (mx : r x K) : r (a x) N.omegaOne ∧ r x (g (a x)) := by
    obtain ⟨s,ms,xs⟩ := (h.mem_unionSet _ _).1 (sub _ mx)
    obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cg _ _).1 ms
    exact (rel _ _).1 (pick x ⟨i,(rel _ _).2 ⟨mi,xs⟩⟩)
  obtain ⟨j,mj,above⟩ := N.omegaOne_regular (A:=h.classImage ca K) (fun i mi => by
    obtain ⟨x,mx,rfl⟩ := (h.mem_classImage ca _ _).1 mi
    exact (index mx).1) ((CardLE.image_le ca).trans size)
  refine ⟨before j,?_,smallBefore mj (fun k mk => count (N.omegaOne_ordinal.1 _ mj _ mk)),?_⟩
  · intro x mx
    have ij := above _ ((h.mem_classImage ca _ _).2 ⟨x,mx,rfl⟩)
    exact h.mem_unionPair.2 (Or.inr ((h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cg _ _).2 ⟨a x,ij,rfl⟩,(index mx).2⟩))
  · rw [← eqn (Model.ordinal_mem N.omegaOne_ordinal mj)]
    exact incl mj

end
end Cotorsion.GBC.Wilson.NaturalNumbers
