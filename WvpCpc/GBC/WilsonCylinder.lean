import WvpCpc.GBC.WilsonWordExtension
import WvpCpc.GBC.WilsonFilterExtension

namespace Cotorsion.GBC.Wilson.PowerHom
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {X Y C D f : M} (q : PowerHom h N X Y C D f)
include q

private theorem default_exists : ∃ a, ∀ y, r y Y → r a X := by
  by_cases ne : ∃ y, r y Y
  · obtain ⟨y,hy⟩ := ne
    let n := h.successor h.emptySet
    have en : r h.emptySet n := (h.mem_successor _ _).2 (Or.inl rfl)
    obtain ⟨_,b,fb,ev,_⟩ := (h.classMap_const y).onSet h n
    have ib : IsFunction r n Y b := h.IsFunction_of_values fb (fun i hi => ev _ hi ▸ hy)
    have F := q.fiber_ultra (N.succ N.zero) ib
    obtain ⟨w,fw⟩ := F.nonempty F.univ
    exact ⟨h.value w h.emptySet,fun _ _ => h.value_mem (h.mem_functions.1 fw) en⟩
  · exact ⟨h.emptySet,fun y hy => (ne ⟨y,hy⟩).elim⟩

/-- Every member of a coordinate ultrafilter contains the restriction of an assignment. -/
theorem cylinder_nonempty {n b A : M} (hn : r n N.set) (fb : IsFunction r n Y b)
    (large : r A (fiber (h:=h) (X:=X) (f:=f) n b)) : ∃ a, IsFunction r Y X a ∧ r (h.compose b a) A := by
  classical
  let Q := {p | r (h.second p) n ∧ h.value b (h.second p) = h.first p}
  have cls : Q ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const n))
    (((h.classMap_const b).apply h h.classMap_second).equalizer h h.classMap_first)
  have chr (y i : M) : Rel r Q y i ↔ r i n ∧ h.value b i = y := by simp [h.rel_iff,Q]
  obtain ⟨g,cg,eg⟩ := h.choiceMap cls
  have rep (i : M) (hi : r i n) := (chr _ _).1 (eg (h.value b i) ⟨i,(chr _ _).2 ⟨hi,rfl⟩⟩)
  obtain ⟨_,π,fp,ep,_⟩ := (((h.classMap_const b).apply h h.classMap_id).comp h cg).onSet h n
  have ip : IsFunction r n n π := h.IsFunction_of_values fp (fun i hi => ep i hi ▸ (rep i hi).1)
  have e : h.compose π b = b := h.function_ext (h.compose_function ip fb) fb (fun i hi => by
    rw [h.compose_value ip hi,ep i hi]; exact (rep i hi).2)
  have al := (mem_fiber.1 large).1
  have l := (q.fiber_coherence hn hn fb ip al).2 (by rwa [e])
  obtain ⟨t,ht⟩ := (q.fiber_ultra hn fb).nonempty l
  obtain ⟨ft,tA⟩ := (Word.mem_pull h).1 ht
  obtain ⟨x₀,ex₀⟩ := q.default_exists
  let good := {y | r (g y) n}
  have cg₀ : good ∈ classes := cg.membership h (h.classMap_const n)
  have c := Model.ClassMap.ite h cg₀ ((h.classMap_const t).apply h cg) (h.classMap_const x₀)
  obtain ⟨_,a,fa,ea,_⟩ := c.onSet h Y
  have af : IsFunction r Y X a := by
    refine h.IsFunction_of_values fa (fun y hy => ?_)
    rw [ea y hy]
    by_cases gy : y ∈ good
    · exact dif_pos gy ▸ h.value_mem ft gy
    · exact dif_neg gy ▸ ex₀ y hy
  refine ⟨a,af,?_⟩
  have eqn := h.function_ext (h.compose_function fb af) (h.compose_function ip ft) (fun i hi => by
    rw [h.compose_value fb hi,ea _ (h.value_mem fb hi),dif_pos (show h.value b i ∈ good from (rep i hi).1),
      h.compose_value ip hi,ep i hi]
    rfl)
  exact eqn ▸ tA

end Cotorsion.GBC.Wilson.PowerHom
