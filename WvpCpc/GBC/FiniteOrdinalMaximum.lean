import WvpCpc.GBC.WordInduction
import WvpCpc.GBC.FiniteCardinality

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)

theorem exists_max_of_word {I A w : M} (hw : r w (N.words I)) (ord : ∀ x, r x A → OrdinalIn r x)
    (ex : ∃ x, r x A ∧ r x (h.range w)) : ∃ m, r m A ∧ r m (h.range w) ∧
      ∀ i, r i A → r i (h.range w) → r i m ∨ i=m := by
  classical
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := (SetFormula.exIn 2 (v 0) (.mem (v 2) (v 1))).imp (.exIn 2 (v 0) (.conj (.mem (v 2) (v 1))
    (.allIn 3 (v 0) ((SetFormula.mem (v 3) (v 1)).imp (.disj (.mem (v 3) (v 2)) (.eq (v 3) (v 2)))))))
  let a : Fin 2 → M → M := ![fun _ => A,h.range]
  let P := {t | (∃ x, r x A ∧ r x (h.range t)) → ∃ m, r m A ∧ r m (h.range t) ∧ ∀ i, r i A → r i (h.range t) → r i m ∨ i=m}
  have cP : P ∈ classes := by
    have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) a (fun i => by fin_cases i; exact h.classMap_const _; exact h.classMap_range)
    simpa [P,φ,v,a,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update] using c
  apply N.word_induction cP (fun b fb nonempty => ?_) (fun n _ b fb ih nonempty => ?_) hw ex
  · obtain ⟨_,_,hR⟩ := nonempty
    obtain ⟨k,hk,_⟩ := (word_range fb).1 hR
    exact (h.not_mem_empty k hk).elim
  · let t := h.value b n
    have mem (x : M) := restrict_range_succ (h:=h) (x:=x) fb
    by_cases old : ∃ i, r i A ∧ r i (h.range (h.restrict b n))
    · obtain ⟨m,hm,mR,bound⟩ := ih old
      by_cases lt : r t A ∧ r m t
      · refine ⟨t,lt.1,(mem _).2 (Or.inl rfl),fun i hi ib => ?_⟩
        rcases (mem i).1 ib with eq|prev
        · exact Or.inr eq
        · exact Or.inl ((bound _ hi prev).elim ((ord t lt.1).1 m lt.2 i) (fun e => e.symm ▸ lt.2))
      · refine ⟨m,hm,(mem _).2 (Or.inr mR),fun i hi ib => ?_⟩
        rcases (mem i).1 ib with eq|prev
        · change i=t at eq
          subst i
          exact (h.ordinal_trichotomy (ord t hi) (ord m hm)).imp_right (fun dis => dis.resolve_right (fun e => lt ⟨hi,e⟩))
        · exact bound _ hi prev
    · obtain ⟨i,hi,hin⟩ := nonempty
      have eq := ((mem i).1 hin).resolve_right (fun prev => old ⟨i,hi,prev⟩)
      exact ⟨i,hi,hin,fun j hj jb => Or.inr ((((mem j).1 jb).resolve_right (fun prev => old ⟨j,hj,prev⟩)).trans eq.symm)⟩

end Cotorsion.GBC.Wilson.NaturalNumbers
