import WvpCpc.GBC.InducedSubgraphs

namespace Cotorsion.GBC.BoundedGraph
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- An isomorphism of a skeleton object onto the graph induced on U. -/
structure Chart (S H U K f g : M) : Prop where
  member : r K S
  forward : IsGraphHom r K (inducedGraph h H U) f
  back : IsGraphHom r (inducedGraph h H U) K g
  left : h.compose f g = h.identity (h.first K)
  right : h.compose g f = h.identity U

namespace Chart
variable {S H U K f g : M} (C : Chart (h:=h) S H U K f g)

include C

theorem forward_func : IsFunction r (h.first K) U f := by simpa using (C.forward.values (h:=h)).1

theorem back_func : IsFunction r U (h.first K) g := by simpa using (C.back.values (h:=h)).1

theorem left_value {x : M} (hx : r x (h.first K)) : h.value g (h.value f x)=x :=
  (h.compose_value C.forward_func hx).symm.trans ((congrArg (fun t => h.value t x) C.left).trans (h.identity_value hx))

theorem right_value {x : M} (hx : r x U) : h.value f (h.value g x)=x :=
  (h.compose_value C.back_func hx).symm.trans ((congrArg (fun t => h.value t x) C.right).trans (h.identity_value hx))

theorem inject_back : r g (graphInjections h (inducedGraph h H U) K) := by
  refine (mem_graphInjections h).2 ⟨C.back,(C.back.values (h:=h)).1,fun x hx y hy e => ?_⟩
  simp only [induced_vertices] at hx hy
  exact (C.right_value hx).symm.trans ((congrArg (h.value f) e).trans (C.right_value hy))

theorem inject_forward : r f (graphInjections h K (inducedGraph h H U)) := by
  refine (mem_graphInjections h).2 ⟨C.forward,(C.forward.values (h:=h)).1,fun x hx y hy e => ?_⟩
  exact (C.left_value hx).symm.trans ((congrArg (h.value g) e).trans (C.left_value hy))

theorem inject_to_graph (gg : IsGraph r H) (gK : IsGraph r K) (sub : SubsetOf r U (h.first H)) :
    r f (graphInjections h K H) := by
  have F := h.IsFunction_of_values C.forward_func (fun x hx => sub _ (h.value_mem C.forward_func hx))
  refine (mem_graphInjections h).2 ⟨IsGraphHom.of_values gK gg F ?_,F,((mem_graphInjections h).1 C.inject_forward).2.inj⟩
  intro x y xy hx hy
  exact ((induced_edge h).1 ((C.forward.values (h:=h)).2 _ _ xy hx hy)).1

theorem range_eq : h.range f = U := by
  apply h.extensional
  intro y
  constructor
  · intro hy
    obtain ⟨x,xy⟩ := h.mem_range.1 hy
    obtain ⟨a,b,_,hy,ab⟩ := C.forward_func.1 _ (h.graphEntry_iff.1 xy)
    obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 ab)
    exact hy
  · intro hy
    obtain m := h.value_mem C.back_func hy
    exact h.mem_range.2 ⟨h.value g y,by simpa only [C.right_value hy] using h.entry_value C.forward_func m⟩

end Chart

private theorem chart_class (S H : M) : {p | Chart (h:=h) S H (h.first p) (h.first (h.second p))
    (h.first (h.second (h.second p))) (h.second (h.second (h.second p)))} ∈ classes := by
  let cU := h.classMap_first
  let cK := h.classMap_second.comp h h.classMap_first
  let cf := (h.classMap_second.comp h h.classMap_second).comp h h.classMap_first
  let cg := (h.classMap_second.comp h h.classMap_second).comp h h.classMap_second
  let cH := inducedGraph_class h (h.classMap_const H) cU
  have d := h.class_conj (cK.membership h (h.classMap_const S)) (h.class_conj (cf.membership h (classMap_graphHoms h cK cH))
    (h.class_conj (cg.membership h (classMap_graphHoms h cH cK)) (h.class_conj
      ((h.classMap_compose cf cg).equalizer h ((cK.comp h h.classMap_first).comp h h.classMap_identity))
      ((h.classMap_compose cg cf).equalizer h (cU.comp h h.classMap_identity)))))
  convert d using 1
  ext p
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,mem_graphHoms]
  exact ⟨fun c => ⟨c.member,c.forward,c.back,c.left,c.right⟩,fun ⟨m,f,g,l,rr⟩ => ⟨m,f,g,l,rr⟩⟩

structure Charts (H I S : M) where
  rep : M → M
  inc : M → M
  back : M → M
  rep_class : h.ClassMap rep
  inc_class : h.ClassMap inc
  back_class : h.ClassMap back
  chart : ∀ U, r U (smallSubsets h H I) → Chart (h:=h) S H U (rep U) (inc U) (back U)

/-- By global choice, choose the isomorphisms for all induced subgraphs of size ≤ |I| in the model. -/
theorem charts {I S : M} (sk : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) →
    ∃! K, r K S ∧ Isomorphic h G K) (H : M) : Nonempty (Charts (h:=h) H I S) := by
  let pred := {p | Chart (h:=h) S H (h.first p) (h.first (h.second p)) (h.first (h.second (h.second p))) (h.second (h.second (h.second p)))}
  have c : pred ∈ classes := chart_class S H
  obtain ⟨p,cp,pick⟩ := h.choiceMap c
  have rel (U q : M) : Rel r pred U q ↔ Chart (h:=h) S H U (h.first q) (h.first (h.second q)) (h.second (h.second q)) := by
    simp [h.rel_iff,pred]
  refine ⟨⟨_,_,_,cp.comp h h.classMap_first,(cp.comp h h.classMap_second).comp h h.classMap_first,
    (cp.comp h h.classMap_second).comp h h.classMap_second,fun U hU => (rel U (p U)).1 (pick U ?_)⟩⟩
  obtain ⟨K,⟨mem,g,f,hg,hf,b,a⟩,_⟩ := sk (inducedGraph h H U) (induced_graph h H U) (by simpa using ((mem_smallSubsets h).1 hU).2)
  refine ⟨h.opair K (h.opair f g),(rel _ _).2 ?_⟩
  simp only [h.first_pair,h.second_pair]
  have F := (hf.values (h:=h)).1
  have G := (hg.values (h:=h)).1
  refine ⟨mem,hf,hg,h.function_ext (h.compose_function F G) (h.identity_function _) (fun x hx => ?_),?_⟩
  · rw [h.compose_value F hx,a _ hx,h.identity_value hx]
  · have idf : IsFunction r (h.first (inducedGraph h H U)) (h.first (inducedGraph h H U)) (h.identity U) := by simp only [induced_vertices]; exact h.identity_function U
    apply h.function_ext (h.compose_function G F) idf
    intro x hx
    rw [h.compose_value G hx,b _ hx,h.identity_value ((induced_vertices h H U) ▸ hx)]

end
end Cotorsion.GBC.BoundedGraph
