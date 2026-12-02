import WvpCpc.GBC.PIDSubsetNames
import WvpCpc.GBC.ColoringBounds

namespace Cotorsion.GBC.ForcingOrder.CheckNames
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} (C : P.CheckNames)
noncomputable section

def ValueAt (f i x p : M) := P.ForcesMem (C.name (h.opair i x)) f p

theorem valueAt_class {f i x p : M → M} (cf : h.ClassMap f) (ci : h.ClassMap i) (cx : h.ClassMap x) (cp : h.ClassMap p) :
    {z | C.ValueAt (f z) (i z) (x z) (p z)} ∈ classes := P.forcesMem_class ((ci.pair h cx).comp h C.definable) cf cp

private def possibleTest (p f : M) := {v | ∃ q, r q P.carrier ∧ P.Le q p ∧ C.ValueAt f (h.first v) (h.second v) q}

private theorem possibleTest_class (p f : M) : C.possibleTest p f ∈ classes :=
  h.exists_class (h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
    ((h.classMap_second.pair h (h.classMap_const p)).membership h (h.classMap_const P.order))
    (C.valueAt_class (h.classMap_const f) (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second)))

def possibleValues (D p f i : M) := h.classSection (C.possibleTest_class p f) i D

theorem mem_possibleValues {D p f i x : M} : r x (C.possibleValues D p f i) ↔
    r x D ∧ ∃ q, r q P.carrier ∧ P.Le q p ∧ C.ValueAt f i x q := by
  simp only [possibleValues,possibleTest,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem possibleValues_class (D p f : M) : h.ClassMap (C.possibleValues D p f) :=
  h.classMap_classSection _ h.classMap_id (h.classMap_const D)

def SingleValuedBelow (f I D p : M) := ∀ q, r q P.carrier → P.Le q p → ∀ i, r i I → ∀ x, r x D →
  ∀ y, r y D → C.ValueAt f i x q → C.ValueAt f i y q → x=y

/-- A coordinate of a name for a partial function has at most κ possible values. -/
theorem possibleValues_bound {κ D p f I i : M} (cc : P.SquareCC κ) (single : C.SingleValuedBelow f I D p)
    (mi : r i I) : CardLE h (C.possibleValues D p f i) κ := by
  let B := C.possibleValues D p f i
  let K := {v | r (h.second v) P.carrier ∧ P.Le (h.second v) p ∧ C.ValueAt f i (h.first v) (h.second v)}
  have cK : K ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
    ((h.classMap_second.pair h (h.classMap_const p)).membership h (h.classMap_const P.order))
    (C.valueAt_class (h.classMap_const _) (h.classMap_const _) h.classMap_first h.classMap_second))
  obtain ⟨s,cs,pick⟩ := h.choiceMap cK
  have rel (x q : M) : Rel r K x q ↔ r q P.carrier ∧ P.Le q p ∧ C.ValueAt f i x q := by simp [K,h.rel_iff]
  have atx {x : M} (mx : r x B) : r (s x) P.carrier ∧ P.Le (s x) p ∧ C.ValueAt f i x (s x) := by
    obtain ⟨_,q,good⟩ := C.mem_possibleValues.1 mx
    exact (rel _ _).1 (pick x ⟨q,(rel _ _).2 good⟩)
  have same {x y : M} (mx : r x B) (my : r y B) (comp : P.Compatible (s x) (s y)) : x=y := by
    obtain ⟨t,mt,tx,ty⟩ := comp
    exact single t mt (P.trans _ mt _ (atx mx).1 _ (h.pair_mem_product.1 (P.typed _ (atx mx).2.1)).2
      tx (atx mx).2.1) i mi x (C.mem_possibleValues.1 mx).1 y (C.mem_possibleValues.1 my).1
      (P.forcesMem_mono (atx mx).1 mt tx (atx mx).2.2) (P.forcesMem_mono (atx my).1 mt ty (atx my).2.2)
  let A := h.classImage cs B
  have sub : SubsetOf r A P.carrier := fun _ m => by obtain ⟨x,mx,rfl⟩ := (h.mem_classImage cs _ _).1 m; exact (atx mx).1
  have size := P.cc_of_square (E:=A) cc sub (fun a ma b mb comp => by
    obtain ⟨x,mx,rfl⟩ := (h.mem_classImage cs _ _).1 ma
    obtain ⟨y,my,rfl⟩ := (h.mem_classImage cs _ _).1 mb
    exact congrArg s (same mx my comp))
  apply CardLE.trans (Y:=A) _ size
  exact CardLE.of_classMap cs (fun x mx => (h.mem_classImage cs _ _).2 ⟨x,mx,rfl⟩)
    (fun x mx y my eq => same mx my (by rw [eq]; exact P.compatible_refl (atx my).1))

/-- A κ⁺-cc square bounds all possible values of a ground-indexed name by a ground
subset of size at most κ. -/
theorem ground_cover (N : NaturalNumbers h) {κ D I p f : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (cc : P.SquareCC κ) (idx : CardLE h I κ) (single : C.SingleValuedBelow f I D p) :
    ∃ A, SubsetOf r A D ∧ CardLE h A κ ∧ ∀ i, r i I → ∀ x, r x D →
      ∀ q, r q P.carrier → P.Le q p → C.ValueAt f i x q → r x A := by
  let cf := C.possibleValues_class D p f
  let A := h.unionSet (h.classImage cf I)
  have size := CardLE.indexed_union N cf ok inf idx (fun _ m => C.possibleValues_bound cc single m)
  refine ⟨A,fun x m => ?_,size,fun i mi x mx q mq qp val => ?_⟩
  · obtain ⟨S,ms,xs⟩ := (h.mem_unionSet _ _).1 m
    obtain ⟨i,_,rfl⟩ := (h.mem_classImage cf _ _).1 ms
    exact (C.mem_possibleValues.1 xs).1
  · exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cf _ _).2 ⟨i,mi,rfl⟩,C.mem_possibleValues.2 ⟨mx,q,mq,qp,val⟩⟩

end
end Cotorsion.GBC.ForcingOrder.CheckNames
