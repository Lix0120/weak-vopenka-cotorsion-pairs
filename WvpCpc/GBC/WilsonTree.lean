import WvpCpc.GBC.WilsonRankSequence
import WvpCpc.GBC.WilsonPrefix

namespace Cotorsion.GBC.Wilson
open FilterOn
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace RankData
variable (R : RankData h) (N : NaturalNumbers h) {X Y : M}
noncomputable section

private def trace (b z : M) := h.compose (h.value b (h.first z)) (h.second z)
private theorem trace_class (b : M) : h.ClassMap (trace (h:=h) b) := h.classMap_compose ((h.classMap_const b).apply h h.classMap_first) h.classMap_second

private def good (f I : M) := h.classSection (h.classMap_second.preimage h (R.decreases_class f)) h.emptySet (h.product N.set I)
private theorem mem_good {f I i a : M} : r (h.opair i a) (good R N f I) ↔ r i N.set ∧ r a I ∧ R.Decreases f i a := by
  simp [good,h.mem_classSection,h.pair_mem_product,and_assoc]

private def tree (f b I : M) := h.classImage (trace_class (h:=h) b) (good R N f I)
private theorem mem_tree {f b I t : M} : r t (tree R N f b I) ↔ ∃ i, r i N.set ∧ ∃ a, r a I ∧ R.Decreases f i a ∧ t = h.compose (h.value b i) a := by
  rw [tree,h.mem_classImage]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨i,hi,a,ha,rfl⟩ := h.mem_product.1 ((h.mem_classSection _).1 (show r p (good R N f I) from hp)).1
    exact ⟨i,hi,a,ha,((mem_good R N).1 hp).2.2,by simpa [trace] using e.symm⟩
  · rintro ⟨i,hi,a,ha,g,rfl⟩
    exact ⟨_,(mem_good R N).2 ⟨hi,ha,g⟩,by simp [trace]⟩

private theorem tree_wf {f b : M} (word : ∀ i, r i N.set → r (h.value b i) (N.words Y))
    (chain : ∀ j, r j N.set → ∀ i, r i j → Word.ProperPrefix h (h.value b i) (h.value b j))
    (supp : ∀ i, r i N.set → Term.Supported h (h.functions Y X) (h.domain (h.value b i)) (h.value b i) (h.value f i)) :
    Word.WF h (tree R N f b (h.functions Y X)) := by
  intro S sub ne
  let I := h.functions Y X
  let g := good R N f I
  let K := h.classSection ((h.classMap_second.comp h (trace_class (h:=h) b)).membership h (h.classMap_const S)) h.emptySet g
  have mk (p : M) : r p K ↔ r p g ∧ r (trace (h:=h) b p) S := by simp [K,h.mem_classSection]
  let ranks := h.classImage (R.valueAt_class f h.classMap_first h.classMap_second) K
  have rankspec (z : M) : r z ranks ↔ ∃ i, r i N.set ∧ ∃ a, r a I ∧ R.Decreases f i a ∧
      r (h.compose (h.value b i) a) S ∧ R.valueAt f i a = z := by
    rw [h.mem_classImage]
    constructor
    · rintro ⟨p,hp,e⟩
      obtain ⟨pg,pt⟩ := (mk p).1 hp
      obtain ⟨i,hi,a,ha,rfl⟩ := h.mem_product.1 ((h.mem_classSection _).1 (show r p (good R N f I) from pg)).1
      exact ⟨i,hi,a,ha,((mem_good R N).1 pg).2.2,by simpa [trace] using pt,by simpa using e⟩
    · rintro ⟨i,hi,a,ha,G,st,e⟩
      exact ⟨_,(mk _).2 ⟨(mem_good R N).2 ⟨hi,ha,G⟩,by simpa [trace] using st⟩,by simpa using e⟩
  obtain ⟨t,st⟩ := ne
  obtain ⟨i,hi,a,ha,G,e⟩ := (mem_tree R N).1 (sub t st)
  obtain ⟨z,hz,minz⟩ := h.foundation ranks ⟨_,(rankspec _).2 ⟨i,hi,a,ha,G,e ▸ st,rfl⟩⟩
  obtain ⟨i,hi,a,ha,_,sa,rfl⟩ := (rankspec z).1 hz
  refine ⟨_,sa,?_⟩
  intro t st proper
  obtain ⟨j,hj,c,hc,gj,rfl⟩ := (mem_tree R N).1 (sub t st)
  have wi := (N.word_domain (word i hi)).2
  have wj := (N.word_domain (word j hj)).2
  have fi := h.mem_functions.1 ha
  have fj := h.mem_functions.1 hc
  have d₁ := h.domain_of_function (h.compose_function wi fi)
  have d₂ := h.domain_of_function (h.compose_function wj fj)
  have lt := proper.1
  rw [d₁,d₂] at lt
  have ij : r i j := by
    rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hi) (Model.ordinal_mem N.ordinal hj) with e | e | e
    · exact e
    · subst j; exact (h.mem_irrefl _ lt).elim
    · have o := Model.ordinal_mem N.ordinal (N.word_domain (word j hj)).1
      exact (h.mem_irrefl _ (o.1 _ lt _ (chain i hi j e).1)).elim
  have agree : Term.Agree h (h.domain (h.value b i)) (h.value b i) a c := by
    intro l hl
    have hp := proper.2 l (d₁ ▸ hl)
    rw [h.compose_value wi hl,h.compose_value wj ((Model.ordinal_mem N.ordinal (N.word_domain (word j hj)).1).1 _ lt _ hl)] at hp
    rw [← (chain j hj i ij).2 _ hl] at hp
    exact hp
  have eqn := congrArg R.rank (supp i hi a ha c hc agree)
  apply minz (R.valueAt f j c) _ ((rankspec _).2 ⟨j,hj,c,hc,gj,st,rfl⟩)
  change R.valueAt f i a = R.valueAt f i c at eqn
  rw [eqn]
  exact gj i ij

include R in
/-- The tree of finite restrictions cannot have a descending membership sequence with increasing supports. -/
theorem no_descending {C D q U f b : M} (H : PowerHom h N X Y C D q) (u : UltraOn h (h.functions Y X) U)
    (project : ∀ n, r n N.set → ∀ b, IsFunction r n Y b → ∀ A, SubsetOf r A (h.functions n X) →
      (r (Word.pull h X Y b A) U ↔ r A (PowerHom.fiber (h:=h) (X:=X) (f:=q) n b)))
    (word : ∀ i, r i N.set → r (h.value b i) (N.words Y))
    (succ : ∀ i, r i N.set → Word.ProperPrefix h (h.value b i) (h.value b (h.successor i)))
    (supp : ∀ i, r i N.set → Term.Supported h (h.functions Y X) (h.domain (h.value b i)) (h.value b i) (h.value f i))
    (step : ∀ j, r j N.set → Large r U (fun a => r (h.value (h.value f (h.successor j)) a) (h.value (h.value f j) a))) : False := by
  let I := h.functions Y X
  let A := tree R N f b I
  have sub : SubsetOf r A (N.words X) := by
    intro t ht
    obtain ⟨i,hi,a,ha,_,rfl⟩ := (mem_tree R N).1 ht
    obtain ⟨n,hn,fb⟩ := N.mem_words.1 (word i hi)
    exact N.mem_words.2 ⟨n,hn,h.compose_function fb (h.mem_functions.1 ha)⟩
  have wf := H.wellFounded _ sub (R.tree_wf N word (Word.chain N word succ) supp)
  have positive (i : M) (hi : r i N.set) : r (h.value b i) (h.value q A) := by
    let n := h.domain (h.value b i)
    obtain ⟨hn,fb⟩ := N.word_domain (word i hi)
    let S := h.interSet A (h.functions n X)
    have sn : SubsetOf r S (h.functions n X) := fun _ hs => (h.mem_interSet.1 hs).2
    have la := R.large_decreases N u.toFilterOn step i hi
    obtain ⟨L,lu,good⟩ := la
    have pull : r (Word.pull h X Y (h.value b i) S) U := by
      refine u.mono _ lu _ (fun a ha => ?_) (fun _ ht => h.mem_functions.2 ((Word.mem_pull h).1 ht).1)
      have fa := h.mem_functions.1 (u.sets _ lu a ha)
      exact (Word.mem_pull h).2 ⟨fa,h.mem_interSet.2 ⟨(mem_tree R N).2 ⟨i,hi,a,u.sets _ lu a ha,good a ha,rfl⟩,h.mem_functions.2 (h.compose_function fb fa)⟩⟩
    have laS := (project _ hn _ fb _ sn).1 pull
    exact H.map_mono (fun _ hs => (h.mem_interSet.1 hs).1) sub _ (PowerHom.mem_fiber.1 laS).2
  let g := (h.classMap_const b).apply h h.classMap_id
  let B := h.classImage g N.set
  have m (z : M) : r z B ↔ ∃ i, r i N.set ∧ h.value b i = z := h.mem_classImage g _ _
  obtain ⟨z,zB,last⟩ := wf B (fun t ht => by obtain ⟨i,hi,rfl⟩ := (m t).1 ht; exact positive _ hi)
    ⟨_,(m _).2 ⟨_,N.zero,rfl⟩⟩
  obtain ⟨i,hi,rfl⟩ := (m _).1 zB
  exact last _ ((m _).2 ⟨_,N.succ hi,rfl⟩) (succ _ hi)

end
end RankData
end Cotorsion.GBC.Wilson
