import WvpCpc.GBC.FreeCoefficients

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- Induction on the length of an internal word for any class of the model. -/
theorem word_induction {I : M} {P : Set M} (cP : P ∈ classes)
    (base : ∀ b, IsFunction r h.emptySet I b → b ∈ P)
    (step : ∀ n, r n N.set → ∀ b, IsFunction r (h.successor n) I b → h.restrict b n ∈ P → b ∈ P)
    {w : M} (hw : r w (N.words I)) : w ∈ P := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .all 2 ((AlgebraFormula.function.call [v 0,v 1,v 2]).imp (.pred 0 (v 2)))
  have C : {n | ∀ b, IsFunction r n I b → b ∈ P} ∈ classes := by
    have c := h.formula_class φ (K:=fun _ => P) (fun _ => cP) ![id,fun _ => I] (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
    convert c using 1
    ext n
    simp only [φ,Set.mem_setOf_eq,SetFormula.interpret,SetFormula.interpret_call,GraphFormula.interpret_function,SetTerm.interpret,Function.update,v]
    rfl
  obtain ⟨n,hn,fw⟩ := N.mem_words.1 hw
  exact N.induction_class C base (fun n hn ih b fb => step n hn b fb (ih _ (h.restrict_function
    (fun i hi => h.value_mem fb ((h.mem_successor _ _).2 (Or.inr hi)))))) n hn w fw

theorem restrict_range_succ {I n w : M} (fw : IsFunction r (h.successor n) I w) {x : M} :
    r x (h.range w) ↔ x = h.value w n ∨ r x (h.range (h.restrict w n)) := by
  have f := h.restrict_function (f:=w) (A:=n) (fun i hi => h.value_mem fw ((h.mem_successor _ _).2 (Or.inr hi)))
  rw [word_range fw,word_range f]
  constructor
  · rintro ⟨i,hi,ei⟩
    rcases (h.mem_successor _ _).1 hi with rfl | hj
    · exact Or.inl ei.symm
    · exact Or.inr ⟨i,hj,(h.restrict_value _ hj).trans ei⟩
  · rintro (rfl | ⟨i,hi,e⟩)
    · exact ⟨_,(h.mem_successor _ _).2 (Or.inl rfl),rfl⟩
    · exact ⟨_,(h.mem_successor _ _).2 (Or.inr hi),(h.restrict_value _ hi).symm.trans e⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
