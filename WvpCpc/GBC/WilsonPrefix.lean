import WvpCpc.GBC.WilsonWordExtension

namespace Cotorsion.GBC.Wilson.Word
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

theorem proper_class {s t : M → M} (cs : h.ClassMap s) (ct : h.ClassMap t) :
    {p | ProperPrefix h (s p) (t p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let P : SetFormula 0 := .conj (.mem (v 2) (v 3)) (.allIn 4 (v 2) (.eq (.app (v 0) (v 4)) (.app (v 1) (v 4))))
  let w : Fin 4 → M → M := ![s,t,h.domain ∘ s,h.domain ∘ t]
  have c := h.formula_class P (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> first | assumption | exact cs.comp h h.classMap_domain | exact ct.comp h h.classMap_domain)
  convert c using 1

theorem chain (N : NaturalNumbers h) {Y b : M} (word : ∀ i, r i N.set → r (h.value b i) (N.words Y))
    (step : ∀ i, r i N.set → ProperPrefix h (h.value b i) (h.value b (h.successor i))) :
    ∀ j, r j N.set → ∀ i, r i j → ProperPrefix h (h.value b i) (h.value b j) := by
  let C := {p | ProperPrefix h (h.value b (h.first p)) (h.value b (h.second p))}
  have cc : C ∈ classes := proper_class ((h.classMap_const b).apply h h.classMap_first) ((h.classMap_const b).apply h h.classMap_second)
  let v := Expr.var (A:=ℕ)
  let P : SetFormula 1 := .allIn 1 (v 0) (.pred 0 (.pair (v 1) (v 0)))
  have cls := h.formula_class P (K:=fun _ => C) (fun _ => cc) (n:=0) (fun _ => id) (fun _ => h.classMap_id)
  have c : {j | ∀ i, r i j → ProperPrefix h (h.value b i) (h.value b j)} ∈ classes := by
    simpa [P,v,C,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update] using cls
  apply N.induction_class c (fun i hi => (h.not_mem_empty i hi).elim)
  intro j hj ih i hi
  rcases (h.mem_successor _ _).1 hi with rfl | ij
  · exact step _ hj
  · have p := ih i ij
    have s := step j hj
    have dom (j : M) (hj : r j N.set) := Model.ordinal_mem N.ordinal (N.word_domain (word j hj)).1
    exact ⟨(dom _ (N.succ hj)).1 _ s.1 _ p.1,fun l hl => (p.2 _ hl).trans (s.2 _ ((dom _ hj).1 _ p.1 _ hl))⟩

end Cotorsion.GBC.Wilson.Word
