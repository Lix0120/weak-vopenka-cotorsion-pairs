import WvpCpc.GBC.HullForcingOrder

namespace Cotorsion.GBC
open Set Wilson Wilson.DirectedSet
open InverseSystem.Material (Expr)
universe u v
variable {M : Type u} {C : Type v} {r : M → M → Prop} {classes : Set (Set M)}

namespace ForcingOrder.PIDSyntax
open SetFormula
variable (h : Model r classes)
private abbrev v := Expr.var (A := ℕ)
private abbrev sub (i j : ℕ) := subset.call [v i,v j]
private abbrev col (f i j : ℕ) := Expr.app (v f) (.pair (v i) (v j))

def upper : SetFormula 0 :=
  .all 2 ((sub 2 1).imp ((cardinalLE.call [v 2,v 0]).imp
    (exIn 3 (v 1) (allIn 4 (v 2) (sub 4 3)))))

theorem upper_iff (ρ : ℕ → M) : upper.interpret h Fin.elim0 ρ ↔
    ∀ A, SubsetOf r A (ρ 1) → CardLE h A (ρ 0) → ∃ z, r z (ρ 1) ∧ ∀ x, r x A → SubsetOf r x z := by
  simp only [upper,sub,interpret_call,subset_iff,cardinalLE_iff,exIn,allIn,interpret]
  simp [Function.update,SetTerm.interpret]

def directed : SetFormula 0 :=
  allIn 1 (v 0) (allIn 2 (v 0) (exIn 3 (v 0) ((sub 1 3).conj (sub 2 3))))

theorem directed_iff (ρ : ℕ → M) : directed.interpret h Fin.elim0 ρ ↔ Directed (r:=r) (ρ 0) := by
  simp only [directed,sub,interpret_call,subset_iff,allIn,exIn,interpret]
  simp [Function.update,SetTerm.interpret,Wilson.DirectedSet.Directed]

private def inUnion : SetFormula 0 := allIn 3 (v 0)
  ((.mem (v 3) (v 1) : SetFormula 0).disj (.mem (v 3) (v 2)))

private theorem inUnion_iff (ρ : ℕ → M) : inUnion.interpret h Fin.elim0 ρ ↔
    SubsetOf r (ρ 0) (h.unionPair (ρ 1) (ρ 2)) := by
  simp [inUnion,allIn,interpret,SetTerm.interpret,Function.update,SubsetOf,h.mem_unionPair]

private def triangle : SetFormula 0 :=
  (inUnion.call [col 0 1 3,col 0 1 2,col 0 2 3]).conj
    (inUnion.call [col 0 1 2,col 0 1 3,col 0 2 3])

private theorem triangle_iff (ρ : ℕ → M) : triangle.interpret h Fin.elim0 ρ ↔
    Triangle (h:=h) (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp only [triangle,interpret,interpret_call,inUnion_iff]
  rfl

private def cofinal : SetFormula 0 :=
  (sub 1 0).conj (allIn 2 (v 0) (exIn 3 (v 1) (sub 2 3)))

private theorem cofinal_iff (ρ : ℕ → M) : cofinal.interpret h Fin.elim0 ρ ↔
    Cofinal (r:=r) (ρ 0) (ρ 1) := by
  simp only [cofinal,sub,interpret_call,subset_iff,exIn,allIn,interpret]
  simp [Function.update,SetTerm.interpret,Cofinal]

def bounded : SetFormula 0 :=
  let diag := allIn 5 (v 1) (.eq (col 4 5 5) (v 3))
  let tri := allIn 5 (v 1) (allIn 6 (v 1) (allIn 7 (v 1)
    ((sub 5 6).imp ((sub 6 7).imp (triangle.call [v 4,v 5,v 6,v 7])))))
  let bound := allIn 7 (v 5) (allIn 8 (v 5)
    ((sub 7 8).imp (subset.call [col 4 7 8,v 6])))
  let homogeneous : SetFormula 0 := .ex 5 ((cofinal.call [v 1,v 5]).conj (exIn 6 (v 0) bound))
  .all 4 ((AlgebraFormula.function.call [v 2,v 0,v 4]).imp (diag.imp (tri.imp homogeneous)))

set_option maxRecDepth 8000 in
theorem bounded_iff (ρ : ℕ → M) (N : NaturalNumbers h) (omega : ρ 0=N.set)
    (prod : ρ 2=h.product (ρ 1) (ρ 1)) (zero : ρ 3=h.emptySet) :
    bounded.interpret h Fin.elim0 ρ ↔ BoundedSubadditive N (ρ 1) := by
  simp only [bounded,allIn,exIn,interpret,interpret_call,sub,subset_iff,triangle_iff,
    cofinal_iff,GraphFormula.interpret_function]
  simp [interpret_call,subset_iff,Function.update,SetTerm.interpret,col,omega,prod,zero,BoundedSubadditive]

end ForcingOrder.PIDSyntax

namespace ClassHull.IsElementary
open ForcingOrder.PIDSyntax
variable {c : C → Set M} {T : ClassHull M C} (E : T.IsElementary r c)
variable {d : Set (Set T.sets)} (w : Model (T.mem r) d) (h : Model r classes)
include E

theorem emptySet : w.emptySet.1=h.emptySet := by
  have tr := E.pure (Elementary.all (Elementary.mem 0 1).neg : Elementary 0 1) ![w.emptySet]
  simp only [Elementary.realize,Elementary.realize_neg,Fin.cons_zero,Fin.cons_one] at tr
  exact h.extensional _ _ (fun z => ⟨fun m => (tr.1 w.not_mem_empty z m).elim,
    fun m => (h.not_mem_empty _ m).elim⟩)

include w h in
theorem directedSet (D : T.sets) : Directed (r:=T.mem r) D ↔ Directed (r:=r) D.1 := by
  have tr := E.pureSetFormula w h directed ![D]
  rwa [directed_iff,directed_iff] at tr

theorem upperBounds (κ D : T.sets) :
    (∀ A, SubsetOf (T.mem r) A D → CardLE w A κ →
      ∃ z, T.mem r z D ∧ ∀ x, T.mem r x A → SubsetOf (T.mem r) x z) ↔
    ∀ A, SubsetOf r A D.1 → CardLE h A κ.1 → ∃ z, r z D.1 ∧ ∀ x, r x A → SubsetOf r x z := by
  have tr := E.pureSetFormula w h upper ![κ,D]
  rwa [upper_iff,upper_iff] at tr

theorem boundedSubadditive (N : NaturalNumbers h) (hn : N.set ∈ T.sets) (D : T.sets) :
    BoundedSubadditive (E.naturalNumbers w N hn) D ↔ BoundedSubadditive N D.1 := by
  let W := E.naturalNumbers w N hn
  let x := ![W.set,D,w.product D D,w.emptySet]
  have tr := E.pureSetFormula w h bounded x
  exact (bounded_iff w _ W rfl rfl rfl).symm.trans
    (tr.trans (bounded_iff h _ N rfl (E.product w h D D) (E.emptySet w h)))

end ClassHull.IsElementary
end Cotorsion.GBC
