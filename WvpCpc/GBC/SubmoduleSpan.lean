import WvpCpc.GBC.Submodules
import WvpCpc.GBC.ClassSeparation

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

private theorem closedClass (R : RingFields M) (X : Fields M) :
    {S | Closed (h:=h) S R X} ∈ classes := by
  open AlgebraFormula in
  let φ : SetFormula 0 := conjunction [
    .allIn 9 (var 0) (.mem (var 9) (var 1)),
    .mem (var 2) (var 0),
    forallIn [(9,var 0),(10,var 0)] (.mem (bin (var 3) (var 9) (var 10)) (var 0)),
    forallIn [(9,var 5),(10,var 0)] (.mem (bin (var 4) (var 9) (var 10)) (var 0))]
  let F : Fin 6 → M → M := ![id,fun _=>X 0,fun _=>X 1,fun _=>X 2,fun _=>X 3,fun _=>R 0]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) F (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  convert c using 1
  ext S
  simp only [Set.mem_setOf_eq,φ,AlgebraFormula.conjunction,AlgebraFormula.forallIn,SetFormula.allIn,SetFormula.interpret,
    SetTerm.interpret,AlgebraFormula.var,AlgebraFormula.bin,Function.update,F,id_eq]
  exact ⟨fun C => ⟨C.subset,C.zero_mem,C.add_mem,C.smul_mem,id⟩, fun ⟨a,b,c,d,_⟩ => ⟨a,b,c,d⟩⟩

private theorem spanClass (R : RingFields M) (X : Fields M) (A : M) :
    {x | ∀ S, Closed (h:=h) S R X → SubsetOf r A S → r x S} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .all 2 ((SetFormula.pred 0 (v 2)).imp ((SetFormula.allIn 3 (v 1) (.mem (v 3) (v 2))).imp (.mem (v 0) (v 2))))
  have c := h.formula_class φ (K:=fun _ => {S | Closed (h:=h) S R X}) (fun _=>closedClass R X)
    (![id,fun _=>A] : Fin 2 → M → M) (fun i => by fin_cases i; exact h.classMap_id; exact h.classMap_const _)
  simpa [φ,v,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,SubsetOf] using c

def span (R : RingFields M) (X : Fields M) (A : M) := (h.separation _ (spanClass (h:=h) R X A) (X 0)).choose

theorem mem_span {R : RingFields M} {X : Fields M} {A x : M} :
    r x (span (h:=h) R X A) ↔ r x (X 0) ∧ ∀ S, Closed (h:=h) S R X → SubsetOf r A S → r x S :=
  (h.separation _ (spanClass (h:=h) R X A) (X 0)).choose_spec x

theorem span_closed {R : RingFields M} {X : Fields M} (V : RightModule h R X) (A : M) : Closed (h:=h) (span (h:=h) R X A) R X := by
  refine ⟨fun _ hx => (mem_span.1 hx).1,mem_span.2 ⟨V.zero_mem,fun _ C _ => C.zero_mem⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨xm,xc⟩ := mem_span.1 hx
    obtain ⟨ym,yc⟩ := mem_span.1 hy
    exact mem_span.2 ⟨h.bin_mem V.add_func xm ym,fun S C sub => C.add_mem _ (xc S C sub) _ (yc S C sub)⟩
  · intro a ha x hx
    obtain ⟨xm,xc⟩ := mem_span.1 hx
    exact mem_span.2 ⟨h.bin_mem V.smul_func ha xm,fun S C sub => C.smul_mem _ ha _ (xc S C sub)⟩

theorem subset_span {R : RingFields M} {X : Fields M} {A : M} (sub : SubsetOf r A (X 0)) : SubsetOf r A (span (h:=h) R X A) :=
  fun x hx => mem_span.2 ⟨sub x hx,fun _ _ inc=>inc x hx⟩

theorem span_le {R : RingFields M} {X : Fields M} {A S : M} (C : Closed (h:=h) S R X) (sub : SubsetOf r A S) :
    SubsetOf r (span (h:=h) R X A) S := fun _ hx => (mem_span.1 hx).2 S C sub

end
end Cotorsion.GBC.InternalModule
