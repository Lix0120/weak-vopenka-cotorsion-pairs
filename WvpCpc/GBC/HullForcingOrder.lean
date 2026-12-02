import WvpCpc.GBC.CountableModel
import WvpCpc.GBC.PIDSentence
import WvpCpc.GBC.RelationalHomName

namespace Cotorsion.GBC.ClassHull.IsElementary
open Set Wilson FirstOrder
universe u v
variable {M : Type u} {C : Type v} {r : M → M → Prop} {c : C → Set M} {T : ClassHull M C}
variable (E : T.IsElementary r c) {classes : Set (Set M)} {d : Set (Set T.sets)}
variable (w : Model (T.mem r) d) (h : Model r classes)
include E

theorem pure {n} (φ : Elementary 0 n) (x : Fin n → T.sets) :
    φ.realize (T.mem r) Fin.elim0 x ↔ φ.realize r Fin.elim0 (Subtype.val ∘ x) := by
  have tr := E.elementary φ Fin.elim0 x
  rwa [Subsingleton.elim (T.pred c ∘ Fin.elim0) Fin.elim0,
    Subsingleton.elim (c ∘ (Subtype.val ∘ Fin.elim0)) Fin.elim0] at tr

theorem setFormula {k n} (φ : SetFormula k) (K : Fin k → T.classes)
    (σ : ℕ → Fin n) (x : Fin n → T.sets) :
    φ.interpret w (T.pred c ∘ K) (x ∘ σ) ↔
      φ.interpret h (c ∘ (Subtype.val ∘ K)) (Subtype.val ∘ x ∘ σ) := by
  have tr := E.elementary (φ.compile (fun i => .var (σ i))) K x
  simpa only [SetFormula.realize_compile w,SetFormula.realize_compile h,SetTerm.interpret] using tr

def slot (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem pureSetFormula {n} (φ : SetFormula 0) (x : Fin (n+1) → T.sets) :
    φ.interpret w Fin.elim0 (x ∘ slot n) ↔ φ.interpret h Fin.elim0 (Subtype.val ∘ x ∘ slot n) := by
  have tr := E.setFormula w h φ Fin.elim0 (slot n) x
  rwa [Subsingleton.elim (T.pred c ∘ Fin.elim0) Fin.elim0,
    Subsingleton.elim (c ∘ (Subtype.val ∘ Fin.elim0)) Fin.elim0] at tr

theorem opair (x y : T.sets) : (w.opair x y).1 = h.opair x.1 y.1 := by
  have tr := E.pure (Elementary.ordered (n:=3) 0 1 2) ![x,y,w.opair x y]
  rw [Elementary.realize_ordered,Elementary.realize_ordered] at tr
  exact h.ordered_iff.1 (tr.1 (w.is_opair x y))

theorem subset (x y : T.sets) : SubsetOf (T.mem r) x y ↔ SubsetOf r x.1 y.1 := by
  have tr := E.pure (Elementary.subsetOf (n:=2) 0 1) ![x,y]
  rwa [Elementary.realize_subsetOf,Elementary.realize_subsetOf] at tr

theorem ordinal (x : T.sets) : OrdinalIn (T.mem r) x ↔ OrdinalIn r x.1 := by
  have tr := E.pure (Elementary.ordinal (n:=1) 0) ![x]
  rwa [Elementary.realize_ordinal,Elementary.realize_ordinal] at tr

variable {h} in
def naturalNumbers (N : NaturalNumbers h) (m : N.set ∈ T.sets) : NaturalNumbers w := by
  let a : T.sets := ⟨N.set,m⟩
  have ind := E.pure (Elementary.inductiveSet (n:=1) 0) ![a]
  rw [Elementary.realize_inductiveSet,Elementary.realize_inductiveSet] at ind
  have hi := w.inductive_iff.1 (ind.2 (h.inductive_iff.2 ⟨N.zero_mem,N.succ_mem⟩))
  refine ⟨a,(E.ordinal a).2 N.ordinal,hi.1,hi.2,?_⟩
  intro s hs
  have tr := E.pure (Elementary.inductiveSet (n:=1) 0) ![s]
  rw [Elementary.realize_inductiveSet,Elementary.realize_inductiveSet] at tr
  exact (E.subset a s).2 (N.least s.1 (tr.1 hs))

theorem product (x y : T.sets) : (w.product x y).1 = h.product x.1 y.1 := by
  let φ : Elementary 0 3 := .all ((Elementary.mem 0 3).iff
    (Elementary.ex ((Elementary.mem 0 2).conj (Elementary.ex ((Elementary.mem 0 4).conj (Elementary.ordered 1 0 2))))))
  have tr := E.pure φ ![x,y,w.product x y]
  simp only [φ,Elementary.realize,Elementary.realize_iff,Elementary.realize_ex,
    Elementary.realize_conj,Elementary.realize_ordered] at tr
  have transfer : (∀ z, T.mem r z (w.product x y) ↔ ∃ a, T.mem r a x ∧
      ∃ b, T.mem r b y ∧ OrderedPair (T.mem r) a b z) ↔
      ∀ z, r z (w.product x y).1 ↔ ∃ a, r a x.1 ∧ ∃ b, r b y.1 ∧ OrderedPair r a b z := tr
  have localProduct : ∀ z, T.mem r z (w.product x y) ↔ ∃ a, T.mem r a x ∧
      ∃ b, T.mem r b y ∧ OrderedPair (T.mem r) a b z := by
    intro z
    simp only [w.ordered_iff,w.mem_product]
  apply h.extensional
  intro z
  simpa only [h.ordered_iff,h.mem_product] using transfer.1 localProduct z

variable {h} in
noncomputable def restrictOrder (P : ForcingOrder h) (pc : P.carrier ∈ T.sets) (po : P.order ∈ T.sets) :
    ForcingOrder w where
  carrier := ⟨P.carrier,pc⟩
  order := ⟨P.order,po⟩
  typed := by
    intro x mx
    change r x.1 (w.product _ _).1
    rw [E.product w h]
    exact P.typed x.1 mx
  nonempty := by
    have tr := E.pure (Elementary.ex (.mem 0 1) : Elementary 0 1) ![⟨P.carrier,pc⟩]
    simp only [Elementary.realize_ex,Elementary.realize,Fin.cons_zero,Fin.cons_one] at tr
    exact tr.2 P.nonempty
  refl := by
    intro p mp
    change r (w.opair p p).1 P.order
    rw [E.opair w h]
    exact P.refl _ mp
  trans := by
    intro p mp q mq s ms pq qs
    change r (w.opair p q).1 P.order at pq
    change r (w.opair q s).1 P.order at qs
    change r (w.opair p s).1 P.order
    simp only [E.opair w h] at pq qs ⊢
    exact P.trans _ mp _ mq _ ms pq qs
  antisymm := by
    intro p mp q mq pq qp
    change r (w.opair p q).1 P.order at pq
    change r (w.opair q p).1 P.order at qp
    simp only [E.opair w h] at pq qp
    exact Subtype.ext (P.antisymm _ mp _ mq pq qp)

end Cotorsion.GBC.ClassHull.IsElementary
