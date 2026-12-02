import WvpCpc.GBC.TowerStages

namespace Cotorsion.GBC.InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M}
noncomputable section
open scoped Classical

theorem node_injective {X Y : Fields M} {F T : M} (e : node h X F = node h Y T) : X = Y ∧ F = T :=
  ⟨InternalModule.code_injective h (h.opair_inj e).1,(h.opair_inj e).2⟩

/-- The equation of the tower recursion on each ordinal. -/
structure IsRecursion (c : Choices h C R) (hc : C 0 ∈ classes) (X : Fields M) (G : Set M) : Prop where
  class_mem : G ∈ classes
  indexed : ∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p
  stages : ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧ ∃ s,
    (∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) ∧ ∀ y, Rel r G a y ↔ y = c.step hc X s

variable {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
include T
namespace IsRecursion

theorem good_at {a : M} (ha : OrdinalIn r a) (H : GoodStage h R G a) {X : Fields M} {F : M} (e : Rel r G a (node h X F)) :
    RightModule h R X ∧ ∀ i, r i a → ∀ (Y : Fields M) U, Rel r G i (node h Y U) →
    Linear h (R 0) X Y (h.value F i) ∧
      ∀ j, r j i → ∀ x, r x (X 0) → h.value (h.value U j) (h.value (h.value F i) x) = h.value (h.value F j) x := by
  obtain ⟨Y,U,ey,hy,pp⟩ := H
  obtain ⟨rfl,rfl⟩ := node_injective ((T.stages a ha).1.unique e ey)
  exact ⟨hy,pp⟩

theorem history_node {a s : M} (ha : OrdinalIn r a)
    (hs : ∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) (ih : ∀ i, r i a → GoodStage h R G i) (i : M) (hi : r i a) :
    Rel r G i (node h (object h s i) (h.second (h.value s i))) ∧
      h.value s i = node h (object h s i) (h.second (h.value s i)) := by
  obtain ⟨Y,U,ey,_,_⟩ := ih i hi
  have ev := h.initial_value hs hi ey (T.stages i (Model.ordinal_mem ha hi)).1
  simp only [object,ev,node,h.first_pair,h.second_pair,readFields_code]
  exact ⟨ey,True.intro⟩

private theorem extend_successor {a b : M} (ha : OrdinalIn r a) (ea : h.successor b = a)
    (ih : ∀ i, r i a → GoodStage h R G i) {Y N : Fields M} {D S p : M}
    (old : Rel r G b (node h N D)) (new : Rel r G a (node h Y S))
    (hY : RightModule h R Y) (hp : Linear h (R 0) Y N p)
    (es : ∀ i, r i a → h.value S i = if i = b then p else h.compose p (h.value D i)) : GoodStage h R G a := by
  have hb : r b a := ea ▸ (h.mem_successor b b).2 (Or.inl rfl)
  have ob := Model.ordinal_mem ha hb
  have hn := T.good_at ob (ih b hb) old
  refine ⟨Y,S,new,hY,fun i hi Z F ez => ?_⟩
  rcases (h.mem_successor _ _).1 (ea ▸ hi : r i (h.successor b)) with ei | ib
  · subst i
    obtain ⟨rfl,rfl⟩ := node_injective ((T.stages b ob).1.unique ez old)
    rw [es b hb,if_pos rfl]
    refine ⟨hp,fun j hj x hx => ?_⟩
    have ne : j ≠ b := fun eq => h.mem_irrefl b (eq ▸ hj)
    rw [es j (ha.1 _ hb _ hj),if_neg ne,h.compose_value hp.func hx]
  · have ne : i ≠ b := fun eq => h.mem_irrefl b (eq ▸ ib)
    have lin := hn.2 i ib Z F ez
    rw [es i hi,if_neg ne]
    refine ⟨Linear.compose h hY hp lin.1,fun j ji x hx => ?_⟩
    have jb := ob.1 _ ib _ ji
    have nb : j ≠ b := fun eq => h.mem_irrefl b (eq ▸ jb)
    rw [es j (ha.1 _ hi _ ji),if_neg nb,h.compose_value hp.func hx,h.compose_value hp.func hx]
    exact lin.2 j ji _ (h.value_mem hp.func hx)

private theorem step_good {a : M} (ha : OrdinalIn r a) (hX : RightModule h R X₀) (ih : ∀ i, r i a → GoodStage h R G i) :
    GoodStage h R G a := by
  obtain ⟨_,s,hs,ev⟩ := T.stages a ha
  have dom := h.initial_domain hs (fun i hi => (T.stages i (Model.ordinal_mem ha hi)).1.exists)
  have hsNode := T.history_node ha hs ih
  have hp (i : M) (hi : r i a) := T.good_at (Model.ordinal_mem ha hi) (ih i hi) (hsNode i hi).1
  by_cases zero : a = h.emptySet
  · obtain rfl := zero
    exact ⟨X₀,h.emptySet,(ev _).2 (by simp [Choices.step,dom]),hX,fun i hi => (h.not_mem_empty i hi).elim⟩
  let b := Choices.prior h s
  by_cases succ : h.successor b = a
  · have hb : r b a := succ ▸ (h.mem_successor b b).2 (Or.inl rfl)
    let N := object h s b
    let B := h.second (h.value s b)
    have old : Rel r G b (node h N B) := (hsNode b hb).1
    have prev : Choices.previousObject h s = InternalModule.code h N := by
      change h.first (h.value s b) = _
      exact congrArg h.first (hsNode b hb).2 |>.trans (h.first_pair _ _)
    have src := (hp b hb).1
    have next : ∃ Y : Fields M, c.nextObject s = InternalModule.code h Y ∧ RightModule h R Y ∧ Linear h (R 0) Y N (c.nextArrow s) := by
      by_cases inside : InternalModule.code h N ∈ C 0
      · obtain ⟨eo,ef⟩ := c.next_of_inside prev inside
        exact ⟨N,eo,src,ef ▸ Linear.identity h N src⟩
      · obtain ⟨K,Y,j,eo,_,hy,_,sh,_⟩ := c.next_of_outside prev ((isModule_iff_rightModule h C R N).2 src) inside
        exact ⟨Y,eo,(isModule_iff_rightModule h C R Y).1 hy,((shortExact_iff h C).1 sh).right⟩
    obtain ⟨Y,eo,hy,lin⟩ := next
    let S := h.second (c.successorNode hc s)
    have nodeEq : c.successorNode hc s = node h Y S := by simp [S,Choices.successorNode,node,eo]
    have suc : h.successor (Choices.prior h s) = a := succ
    have new : Rel r G a (node h Y S) := (ev _).2 (by simp [Choices.step,dom,zero,suc,nodeEq])
    apply T.extend_successor ha succ ih old new hy lin
    intro i hi
    exact (c.successor_value hc s).2 i (dom ▸ hi)
  · have co (i : M) (hi : r i (h.domain s)) := (hp i (dom ▸ hi)).1
    have ar (i : M) (hi : r i (h.domain s)) (j : M) (hj : r j (h.domain s)) (e : r i j) :
        Linear h (R 0) (object h s j) (object h s i) (leg h s i j) :=
      ((hp j (dom ▸ hj)).2 i e _ _ (hsNode i (dom ▸ hi)).1).1
    obtain ⟨Y,π,next,hY,hπ,_⟩ := c.limit_of_history co ar
    have suc : h.successor (Choices.prior h s) ≠ a := succ
    have new : Rel r G a (node h Y π) := (ev _).2 (by simp [Choices.step,dom,zero,suc,next])
    refine ⟨Y,π,new,(isModule_iff_rightModule h C R Y).1 hY,fun i hi Z F ee => ?_⟩
    obtain ⟨ez,ef⟩ := node_injective ((T.stages i (Model.ordinal_mem ha hi)).1.unique (hsNode i hi).1 ee)
    have hi' : r i (h.domain s) := dom ▸ hi
    have ln := hπ.1 i hi'
    rw [ofHistory_stage h hi',ez] at ln
    refine ⟨ln,fun j ji x hx => ?_⟩
    have hj' : r j (h.domain s) := dom ▸ ha.1 _ hi _ ji
    have e := hπ.2 j hj' i hi' (h.pair_mem_membershipPairs.2 ⟨hj',hi',ji⟩) x hx
    rwa [ofHistory_transition h hj' hi' ji,leg,ef] at e

/-- Internal transfinite induction proves that every stage is a module and that the tower maps commute. -/
theorem goodStages (hX : RightModule h R X₀) : ∀ a, OrdinalIn r a → GoodStage h R G a := by
  classical
  intro a ha
  by_contra no
  obtain ⟨b,⟨hb,fail⟩,minimal⟩ := h.class_foundation (badStages_mem h R T.class_mem) ⟨a,ha,no⟩
  exact fail (T.step_good hb hX (fun i hi => by
    by_contra bad
    exact minimal i hi ⟨Model.ordinal_mem hb hi,bad⟩))

end IsRecursion
end
end Cotorsion.GBC.InternalModule.Diagram
