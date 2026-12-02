import WvpCpc.GBC.PIDForcedPairs
import WvpCpc.GBC.ColoringDescent

namespace Cotorsion.GBC.ForcingOrder
open Wilson Wilson.DirectedSet InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

def singleValuedFormula : Elementary 0 1 :=
  .all (.all (.all ((Elementary.entry 3 2 1).imp ((Elementary.entry 3 2 0).imp (.eq 1 0)))))

theorem realize_singleValued {A : Type*} (m : A → A → Prop) (f : A) :
    singleValuedFormula.realize m Fin.elim0 ![f] ↔ ∀ i x y, GraphEntry m f i x → GraphEntry m f i y → x=y := by
  simp [singleValuedFormula,Elementary.realize,Elementary.realize_entry]
  rfl

theorem singleValuedBelow_of_forces (C : P.CheckNames) {I D f p : M} (_mp : r p P.carrier)
    (single : P.Forces singleValuedFormula ![f] p) : C.SingleValuedBelow f I D p := by
  intro q mq qp i _ x _ y _ ix iy
  let v : Fin 4 → M := ![C.name y,C.name x,C.name i,f]
  have e1 := (P.forces_entry C v 3 2 1 mq (P.forcesEq_refl _ _ mq) (P.forcesEq_refl _ _ mq)).2 ix
  have e2 := (P.forces_entry C v 3 2 0 mq (P.forcesEq_refl _ _ mq) (P.forcesEq_refl _ _ mq)).2 iy
  exact (P.forcesEq_check C mq).1 (single (C.name i) (C.name x) (C.name y) q mq qp e1 q mq (P.refl _ mq) e2)

theorem ground_cover_of_forced_function (C : P.CheckNames) (N : NaturalNumbers h) {κ D I p f : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ) (idx : CardLE h I κ)
    (mp : r p P.carrier) (single : P.Forces singleValuedFormula ![f] p) :
    ∃ A, SubsetOf r A D ∧ CardLE h A κ ∧ ∀ i, r i I → ∀ x, r x D →
      ∀ q, r q P.carrier → P.Le q p → C.ValueAt f i x q → r x A :=
  C.ground_cover N ok inf cc idx (P.singleValuedBelow_of_forces C mp single)

def cofinalFormula : Elementary 0 3 :=
  .all ((Elementary.mem 0 1).imp (.ex ((Elementary.mem 0 2).conj ((Elementary.mem 0 4).conj (.entry 3 1 0)))))

def boundedFormula : Elementary 0 2 :=
  .all ((Elementary.mem 0 1).imp (.all ((Elementary.mem 0 2).imp (.entry 3 1 0))))

theorem realize_cofinalFormula {A : Type*} (m : A → A → Prop) (D L H : A) :
    cofinalFormula.realize m Fin.elim0 ![D,L,H] ↔ ∀ x, m x D → ∃ y, m y D ∧ m y H ∧ GraphEntry m L x y := by
  simp [cofinalFormula,Elementary.realize,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_entry]
  rfl

theorem realize_boundedFormula {A : Type*} (m : A → A → Prop) (H R : A) :
    boundedFormula.realize m Fin.elim0 ![H,R] ↔ ∀ x, m x H → ∀ y, m y H → GraphEntry m R x y := by
  simp [boundedFormula,Elementary.realize,Elementary.realize_entry]
  rfl

def inclusionPairs (h : Model r classes) (D : M) := (h.separation _ (h.subset_class h.classMap_first h.classMap_second) (h.product D D)).choose

theorem mem_inclusionPairs {D x y : M} : r (h.opair x y) (inclusionPairs h D) ↔ (r x D ∧ r y D) ∧ SubsetOf r x y := by
  simp only [inclusionPairs,(h.separation _ (h.subset_class h.classMap_first h.classMap_second) _).choose_spec,h.pair_mem_product,
    Set.mem_setOf_eq,h.first_pair,h.second_pair]

private theorem bounded_class (c n : M) : {v | SubsetOf r (h.first v) (h.second v) →
    SubsetOf r (color (h:=h) c (h.first v) (h.second v)) n} ∈ classes :=
  h.implication_class (h.subset_class h.classMap_first h.classMap_second)
    (h.subset_class ((h.classMap_const c).apply h (h.classMap_first.pair h h.classMap_second)) (h.classMap_const n))

def boundedPairs (h : Model r classes) (D c n : M) := (h.separation _ (bounded_class (h:=h) c n) (h.product D D)).choose

theorem mem_boundedPairs {D c n x y : M} : r (h.opair x y) (boundedPairs h D c n) ↔
    (r x D ∧ r y D) ∧ (SubsetOf r x y → SubsetOf r (color (h:=h) c x y) n) := by
  simp only [boundedPairs,(h.separation _ (bounded_class (h:=h) c n) _).choose_spec,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair]

def boundedName_of_forces (C : P.CheckNames) {D c n H p : M} (mp : r p P.carrier)
    (cof : P.Forces cofinalFormula ![C.name D,C.name (inclusionPairs h D),H] p)
    (bound : P.Forces boundedFormula ![H,C.name (boundedPairs h D c n)] p) :
    BoundedName (P.below mp) D c n where
  mem q x := P.ForcesMem (C.name x) H q
  mem_class cq cx := P.forcesMem_class (cx.comp h C.definable) (h.classMap_const H) cq
  mono ma mb ba e := P.forcesMem_mono (P.mem_lowerSet.1 ma).1 (P.mem_lowerSet.1 mb).1 ((P.below_le mp mb ma).1 ba) e
  cofinal := by
    intro q ml x mx
    obtain ⟨mq,qp⟩ := P.mem_lowerSet.1 ml
    have ex := cof (C.name x) q mq qp ((P.forcesMem_check C mq).2 mx)
    obtain ⟨t,mt,tq,b,good⟩ := (P.forces_ex _ _).1 ex q mq (P.refl _ mq)
    obtain ⟨inD,rem⟩ := (P.forces_conj _ _ _ mt).1 good
    obtain ⟨inH,rel⟩ := (P.forces_conj _ _ _ mt).1 rem
    obtain ⟨s,ms,st,y,my,eq⟩ := P.locally_equal_of_mem_check C mt inD
    let v : Fin 5 → M := ![b,C.name x,C.name D,C.name (inclusionPairs h D),H]
    have rxy := (P.forces_entry C v 3 1 0 ms (P.forcesEq_refl _ _ ms) eq).1 (P.forces_mono _ _ mt ms st rel)
    have xy := (mem_inclusionPairs.1 ((P.forcesMem_check C ms).1 rxy)).2
    have sq := P.trans _ ms _ mt _ mq st tq
    have ml' := P.mem_lowerSet.2 ⟨ms,P.trans _ ms _ mq _ mp sq qp⟩
    exact ⟨s,ml',(P.below_le mp ml' ml).2 sq,y,my,xy,P.forcesMem_congr ms eq (P.forcesEq_refl _ _ ms) (P.forcesMem_mono mt ms st inH)⟩
  bounded := by
    intro s x y ml _ _ mx my xy
    obtain ⟨ms,sp⟩ := P.mem_lowerSet.1 ml
    let v : Fin 4 → M := ![C.name y,C.name x,H,C.name (boundedPairs h D c n)]
    have yes := bound (C.name x) s ms sp mx (C.name y) s ms (P.refl _ ms) my
    have val := (P.forces_entry C v 3 1 0 ms (P.forcesEq_refl _ _ ms) (P.forcesEq_refl _ _ ms)).1 yes
    exact (mem_boundedPairs.1 ((P.forcesMem_check C ms).1 val)).2 xy

/-- A condition forcing a cofinal set with bounded colors gives a cofinal set in the ground model. -/
theorem coloring_descent_of_forces (C : P.CheckNames) {κ D c n H p : M}
    (cc : P.SquareCC κ) (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (diag : ∀ x, r x D → color (h:=h) c x x=h.emptySet)
    (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)
    (mp : r p P.carrier) (cof : P.Forces cofinalFormula ![C.name D,C.name (inclusionPairs h D),H] p)
    (bound : P.Forces boundedFormula ![H,C.name (boundedPairs h D c n)] p) :
    ∃ A, Cofinal (r:=r) D A ∧ ∀ x, r x A → ∀ y, r y A → SubsetOf r x y → SubsetOf r (color (h:=h) c x y) n :=
  coloring_descent (P.squareCC_below cc mp) upper dir diag tri (P.boundedName_of_forces C mp cof bound)

end
end Cotorsion.GBC.ForcingOrder
