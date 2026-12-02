import WvpCpc.GBC.SubgraphUnions
import WvpCpc.GBC.SubgraphFactorization

namespace Cotorsion.GBC.BoundedGraph
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

theorem small_subset {H I U V : M} (v : r V (smallSubsets h H I)) (uv : SubsetOf r U V) : r U (smallSubsets h H I) := by
  obtain ⟨sub,f,inj⟩ := (mem_smallSubsets h).1 v
  refine (mem_smallSubsets h).2 ⟨fun x hx => sub x (uv x hx),h.restrict f U,
    h.restrict_function (fun x hx => h.value_mem inj.func (uv x hx)),?_⟩
  intro x hx y hy e
  exact inj.inj x (uv x hx) y (uv y hy) ((h.restrict_value f hx).symm.trans (e.trans (h.restrict_value f hy)))

theorem unionPair_small (N : NaturalNumbers h) {H I p U V : M} (ip : Injection h (h.product N.set I) I p)
    (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) : r (h.unionPair U V) (smallSubsets h H I) := by
  let f (n : M) := if n=h.emptySet then U else V
  have cf : h.ClassMap f := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const h.emptySet)) (h.classMap_const U) (h.classMap_const V)
  obtain ⟨_,t,ft,ev,_⟩ := cf.onSet h N.set
  have mem (n : M) : r (f n) (smallSubsets h H I) := by unfold f; split <;> assumption
  have et (n : M) (hn : r n N.set) : h.value t n=f n := ev _ hn
  obtain ⟨W,hw,bound⟩ := smallSubsets_countably_directed N ip _ (h.IsFunction_of_values ft (fun n hn => (et n hn).symm ▸ mem n))
  apply small_subset hw
  intro x hx
  rcases h.mem_unionPair.1 hx with m|m
  · exact bound _ N.zero_mem _ (by simpa only [et _ N.zero_mem,f,ite_true] using m)
  · have sn := N.succ_mem _ N.zero_mem
    have ne : h.successor h.emptySet≠h.emptySet := fun e => h.not_mem_empty h.emptySet ((congrArg (r h.emptySet) e).mp ((h.mem_successor _ _).2 (Or.inl rfl)))
    exact bound _ sn _ (by simpa only [et _ sn,f,if_neg ne] using m)

def Tail (H I A U : M) := r U (smallSubsets h H I) ∧ SubsetOf r A U

structure TailCover (H I A : M) where
  point : M → M
  point_class : h.ClassMap point
  point_tail : ∀ x, r x (h.first H) → Tail (h:=h) H I A (point x)
  point_mem : ∀ x, r x (h.first H) → r x (point x)
  union_tail : ∀ {U V}, Tail (h:=h) H I A U → Tail (h:=h) H I A V → Tail (h:=h) H I A (h.unionPair U V)

theorem tailCover (N : NaturalNumbers h) {H I A p : M} (ip : Injection h (h.product N.set I) I p)
    (nonempty : ∃ i, r i I) (ha : r A (smallSubsets h H I)) : Nonempty (TailCover (h:=h) H I A) := by
  obtain ⟨i,hi⟩ := nonempty
  let C := {z | r (h.first z) (h.second z) ∧ r (h.second z) (smallSubsets h H I) ∧ SubsetOf r A (h.second z)}
  have cc : C ∈ classes := h.class_conj (h.classMap_first.membership h h.classMap_second) (h.class_conj
    (h.classMap_second.membership h (h.classMap_const _)) (h.subset_class (h.classMap_const A) h.classMap_second))
  obtain ⟨q,cq,sel⟩ := h.choiceMap cc
  have rel (x U : M) : Rel r C x U ↔ r x U ∧ Tail (h:=h) H I A U := by simp [C,Tail,h.rel_iff]
  have key (x : M) (hx : r x (h.first H)) : r x (q x) ∧ Tail (h:=h) H I A (q x) := by
    apply (rel x (q x)).1 ∘ sel x
    let T := h.upair x x
    have small : r T (smallSubsets h H I) := by
      obtain ⟨_,u,fu,eu,_⟩ := (h.classMap_const i).onSet h T
      have one (y : M) (hy : r y T) : y=x := (h.mem_upair.1 hy).elim id id
      refine (mem_smallSubsets h).2 ⟨fun y hy => (one y hy).symm ▸ hx,u,h.IsFunction_of_values fu (fun y hy => (eu y hy).symm ▸ hi),?_⟩
      exact fun y hy z hz _ => (one y hy).trans (one z hz).symm
    exact ⟨_,(rel x _).2 ⟨h.mem_unionPair.2 (Or.inr (h.mem_upair.2 (Or.inl rfl))),
      unionPair_small N ip ha small,fun _ m => h.mem_unionPair.2 (Or.inl m)⟩⟩
  exact ⟨⟨q,cq,fun x hx => (key x hx).2,fun x hx => (key x hx).1,fun {U V} u v =>
    ⟨unionPair_small N ip u.1 v.1,fun x hx => h.mem_unionPair.2 (Or.inl (u.2 x hx))⟩⟩⟩

end
end Cotorsion.GBC.BoundedGraph
