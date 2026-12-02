import WvpCpc.GBC.WilsonLocalFunctions
import WvpCpc.GBC.ClassSeparation

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace NaturalNumbers
variable (N : NaturalNumbers h)

theorem cases_ordinal : ∀ n, r n N.set → n = h.emptySet ∨ ∃ i, r i n ∧ n = h.successor i := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 1 := .disj (.eq (v 0) (v 1)) (.exIn 3 (v 0) (.pred 0 (.pair (v 3) (v 0))))
  let w : Fin 2 → M → M := ![id,fun _ => h.emptySet]
  have cls := h.formula_class p (K:=fun _ => h.classGraph h.successor) (fun _ => h.classMap_successor) w
    (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  have e (x y : M) : h.opair x y ∈ h.classGraph h.successor ↔ y = h.successor x := (h.rel_iff _).symm.trans h.rel_classGraph
  have c : {n | n = h.emptySet ∨ ∃ i, r i n ∧ n = h.successor i} ∈ classes := by simpa [p,w,v,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,Function.update,e] using cls
  exact N.induction_class c (Or.inl rfl) (fun i _ _ => Or.inr ⟨i,(h.mem_successor _ _).2 (Or.inl rfl),rfl⟩)

end NaturalNumbers
namespace LocalEmbedding
variable {U W j : M} (J : LocalEmbedding h U W j)
include J

theorem fixed_nat (N : NaturalNumbers h) (nu : r N.set U) : ∀ n, r n N.set → h.value j n = n := by
  have cls := ((h.classMap_const j).apply h h.classMap_id).equalizer h h.classMap_id
  refine N.induction_class cls (J.map_empty (J.source _ nu _ N.zero)) (fun i hi ih => ?_)
  change h.value j (h.successor i) = h.successor i
  rw [J.map_successor (J.source _ nu _ hi) (J.source _ nu _ (N.succ hi)),show h.value j i = i from ih]

theorem fixed_omega (N : NaturalNumbers h) (nu : r N.set U) : h.value j N.set = N.set := by
  let φ : BoundedFormula := .allIn 1 0 (.disj (.allIn 2 1 .falsum) (.exIn 3 1 (.allIn 2 1 (.disj (.eq 2 3) (.mem 2 3)))))
  let σ : ℕ → Fin 1 := fun _ => 0
  have H := J.bounded φ σ ![N.set] (fun i => by fin_cases i; exact nu)
  have prop : ∀ x, r x N.set → (∀ z, ¬ r z x) ∨ ∃ i, r i x ∧ ∀ z, r z x → z = i ∨ r z i := by
    intro x hx
    rcases N.cases_ordinal x hx with rfl | ⟨i,hi,rfl⟩
    · exact Or.inl h.not_mem_empty
    · exact Or.inr ⟨i,hi,fun _ hz => (h.mem_successor _ _).1 hz⟩
  have target : ∀ x, r x (h.value j N.set) → (∀ z, ¬r z x) ∨ ∃ i, r i x ∧ ∀ z, r z x → z = i ∨ r z i := H.1 prop
  have notin : ¬r N.set (h.value j N.set) := by
    intro ne
    rcases target _ ne with zero | ⟨i,hi,last⟩
    · exact zero _ N.zero
    · rcases last _ (N.succ hi) with e | lt
      · have m := (h.mem_successor i i).2 (Or.inl rfl)
        rw [e] at m
        exact h.mem_irrefl i m
      · exact h.mem_irrefl i ((Model.ordinal_mem N.ordinal hi).1 _ lt _ ((h.mem_successor i i).2 (Or.inl rfl)))
  rcases h.ordinal_trichotomy (J.ordinal nu N.ordinal) N.ordinal with lt | e | gt
  · have m := (J.mem (J.source _ nu _ lt) nu).1 lt
    rw [J.fixed_nat N nu _ lt] at m
    exact (h.mem_irrefl _ m).elim
  · exact e
  · exact (notin gt).elim

end LocalEmbedding
end Cotorsion.GBC.Wilson
