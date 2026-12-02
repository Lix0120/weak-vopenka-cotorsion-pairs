import WvpCpc.GBC.GraphPrecomposition
import WvpCpc.GBC.CardinalBounds
import WvpCpc.GBC.NaturalPairing

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S Y : M} (D : Charts (h:=h) H I S)
noncomputable section

/-- The restrictions to one bounded subgraph distinguish all maps in a countable family. -/
theorem separating_stage (N : NaturalNumbers h) (ne : ∃ i, r i I) {p F : M} (ip : Injection h (h.product N.set I) I p)
    (valid : ∀ f, r f F → IsGraphHom r H Y f) (count : CardLE h F N.set) :
    ∃ U, r U (smallSubsets h H I) ∧ ∀ f, r f F → ∀ g, r g F →
      h.compose (D.inc U) f=h.compose (D.inc U) g → f=g := by
  classical
  let R := {t | r (h.second t) (h.first H) ∧
    h.value (h.first (h.first t)) (h.second t) ≠ h.value (h.second (h.first t)) (h.second t)}
  have cR : R ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    (h.class_neg (((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).equalizer h
      ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)))
  obtain ⟨d,cd,ed⟩ := h.choiceMap cR
  have rel (f g x : M) : Rel r R (h.opair f g) x ↔ r x (h.first H) ∧ h.value f x≠h.value g x := by
    simp [R,h.rel_iff]
  let J := h.classImage cd (h.product F F)
  let U := h.interSet (h.first H) J
  obtain ⟨s,ms⟩ := ne
  have ni : CardLE h N.set (h.product N.set I) := CardLE.of_classMap (h.classMap_id.pair h (h.classMap_const s))
    (fun _ m => h.pair_mem_product.2 ⟨m,ms⟩) (fun _ _ _ _ eq => (h.opair_inj eq).1)
  have bs : CardLE h (h.product F F) I := (count.prod count).trans ((show CardLE h (h.product N.set N.set) N.set from N.product_injection).trans (ni.trans ⟨p,ip⟩))
  have small : r U (smallSubsets h H I) := (mem_smallSubsets h).2 ⟨fun _ m => (h.mem_interSet.1 m).1,
    (CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).2)).trans ((CardLE.image_le cd).trans bs)⟩
  refine ⟨U,small,?_⟩
  intro f mf g mg eq
  by_contra apart
  have exists_x : ∃ x, r x (h.first H) ∧ h.value f x ≠ h.value g x := by
    by_contra! everywhere
    exact apart (h.function_ext ((valid f mf).values (h:=h)).1 ((valid g mg).values (h:=h)).1 everywhere)
  obtain ⟨x,mx,nx⟩ := exists_x
  have good := (rel f g _).1 (ed (h.opair f g) ⟨x,(rel f g x).2 ⟨mx,nx⟩⟩)
  let y := d (h.opair f g)
  have my : r y U := h.mem_interSet.2 ⟨good.1,(h.mem_classImage cd _ _).2 ⟨_,h.pair_mem_product.2 ⟨mf,mg⟩,rfl⟩⟩
  have chart := D.chart U small
  have v := h.value_mem chart.back_func my
  let a := h.value (D.back U) y
  have agree := (h.compose_value (g:=f) chart.forward_func v).symm.trans
    ((congrArg (fun t => h.value t a) eq).trans (h.compose_value (g:=g) chart.forward_func v))
  exact good.2 ((congrArg (h.value f) (chart.right_value my).symm).trans (agree.trans (congrArg (h.value g) (chart.right_value my))))

end
end Cotorsion.GBC.BoundedGraph.Charts
