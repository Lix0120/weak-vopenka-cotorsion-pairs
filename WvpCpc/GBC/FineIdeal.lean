import WvpCpc.GBC.FineIdealCover
import WvpCpc.GBC.ForcingCofinalCover
import WvpCpc.GBC.ColoringDescent

namespace Cotorsion.GBC.FineIdeal
open Wilson Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- If the square of the positive quotient by the fine ideal has the κ⁺-chain condition,
each subadditive coloring on the κ⁺-directed set is bounded on a cofinal subset. -/
theorem bounded_of_fine {N : NaturalNumbers h} {κ D : M} (I : FineIdeal N κ D)
    (hω : CardLE h N.set κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (cc : I.forcing.SquareCC κ) : BoundedSubadditive N D := by
  intro c fc diag tri
  let V := BoundedGraph.subsetsLE h κ D
  let C := {p | r (h.second p) D ∧ ∀ x, r x (h.first p) → SubsetOf r x (h.second p)}
  have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.all_mem_class h.classMap_first (h.subset_class h.classMap_second (h.classMap_first.comp h h.classMap_second)))
  obtain ⟨E,cE,pick⟩ := h.choiceMap cC
  have chooseE {a : M} (ma : r a V) : r (E a) D ∧ ∀ x, r x a → SubsetOf r x (E a) := by
    obtain ⟨z,mz,ub⟩ := upper a ((BoundedGraph.mem_subsetsLE h).1 ma).1 ((BoundedGraph.mem_subsetsLE h).1 ma).2
    have rel (y : M) : Rel r C a y ↔ r y D ∧ ∀ x, r x a → SubsetOf r x y := by simp [C,h.rel_iff]
    exact (rel _).1 (pick a ⟨z,(rel z).2 ⟨mz,ub⟩⟩)
  let test := {v | SubsetOf r (h.second (h.first v)) (E (h.second v)) ∧
    SubsetOf r (color (h:=h) c (h.second (h.first v)) (E (h.second v))) (h.first (h.first v))}
  let cx := h.classMap_first.comp h h.classMap_second
  let cb := h.classMap_second.comp h cE
  have ct : test ∈ classes := h.class_conj (h.subset_class cx cb)
    (h.subset_class ((h.classMap_const c).apply h (cx.pair h cb)) (h.classMap_first.comp h h.classMap_first))
  let S (n x : M) := h.classSection ct (h.opair n x) V
  have ms {n x a : M} : r a (S n x) ↔ r a V ∧ SubsetOf r x (E a) ∧ SubsetOf r (color (h:=h) c x (E a)) n := by
    simp only [S,h.mem_classSection,test,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  have cs {n x : M → M} (cn : h.ClassMap n) (cx : h.ClassMap x) : h.ClassMap (fun z => S (n z) (x z)) :=
    h.classMap_classSection ct (cn.pair h cx) (h.classMap_const V)
  let U (n p x : M) := SetIdeal.BelowSet h I.J p (S n x)
  have cov (p : M) (mp : r p I.forcing.carrier) (x : M) (mx : r x D) :
      ∃ q, r q I.forcing.carrier ∧ I.forcing.Le q p ∧ ∃ n, r n N.set ∧ U n q x := by
    apply I.cover mx (cs h.classMap_id (h.classMap_const x)) _ mp
    intro a ma xa
    obtain ⟨mb,ub⟩ := chooseE ma
    exact ⟨color (h:=h) c x (E a),h.value_mem fc (h.pair_mem_product.2 ⟨mx,mb⟩),
      ms.2 ⟨ma,ub x xa,fun _ m => m⟩⟩
  let P := I.forcing
  obtain ⟨n,mn,p,mp,cof⟩ := P.cofinal_cover N cc hω upper U
    (fun cn cp cx => SetIdeal.belowSet_class cp (cs cn cx))
    (fun mp mq qp e => I.ideal.belowSet_mono mp mq qp e) cov
  let K : BoundedName (P.below mp) D c n := {
    mem := U n
    mem_class := fun cp cx => SetIdeal.belowSet_class cp (cs (h.classMap_const n) cx)
    mono := fun ma mb ba e => I.ideal.belowSet_mono (P.mem_lowerSet.1 ma).1 (P.mem_lowerSet.1 mb).1 ((P.below_le mp mb ma).1 ba) e
    cofinal := by
      intro a ma x mx
      obtain ⟨m,ap⟩ := P.mem_lowerSet.1 ma
      obtain ⟨b,mb,ba,y,my,xy,yes⟩ := cof a m ap x mx
      have ml := P.mem_lowerSet.2 ⟨mb,P.trans b mb a m p mp ba ap⟩
      exact ⟨b,ml,(P.below_le mp ml ma).2 ba,y,my,xy,yes⟩
    bounded := by
      intro a x y ma mx my hx hy xy
      obtain ⟨z,xs,ys⟩ := I.ideal.belowSet_inter (P.mem_lowerSet.1 ma).1 hx hy
      obtain ⟨mz,_,bx⟩ := ms.1 xs
      obtain ⟨_,yz,byz⟩ := ms.1 ys
      have bxy := (tri x mx y my (E z) (chooseE mz).1 xy yz).2
      exact fun t mt => (h.mem_unionPair.1 (bxy t mt)).elim (bx t) (byz t) }
  obtain ⟨A,cofinal,bound⟩ := coloring_descent (P.squareCC_below cc mp) upper dir diag tri K
  exact ⟨A,cofinal,n,mn,bound⟩

end
end Cotorsion.GBC.FineIdeal
