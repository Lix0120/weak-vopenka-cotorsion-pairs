import WvpCpc.GBC.ISPStationary
import WvpCpc.GBC.PIDSentence

namespace Cotorsion.GBC.ForcingOrder.ISPSyntax
open Wilson Wilson.DirectedSet SetFormula PIDSyntax
open InverseSystem.Material (Expr)
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
private abbrev v := Expr.var (A:=ℕ)

def small : SetFormula 0 := exIn 2 (v 0) (cardinalLE.call [v 1,v 2])

theorem small_iff (ρ : ℕ → M) : small.interpret h Fin.elim0 ρ ↔ Small h (ρ 0) (ρ 1) := by
  simp only [small,exIn,interpret,interpret_call,cardinalLE_iff]
  simp [Wilson.Small,SetTerm.interpret,Function.update]

def initial : SetFormula 0 := allIn 1 (v 0) ((cardinalLE.call [v 0,v 1]).imp .falsum)

theorem initial_iff (ρ : ℕ → M) : initial.interpret h Fin.elim0 ρ ↔ ∀ k, r k (ρ 0) → ¬CardLE h (ρ 0) k := by
  simp only [initial,allIn,interpret,interpret_call,cardinalLE_iff]
  simp [SetTerm.interpret,Function.update]

def regular : SetFormula 0 := allIn 1 (v 0) (.all 2 ((AlgebraFormula.function.call [v 1,v 0,v 2]).imp
  ((allIn 3 (v 0) (exIn 4 (v 1) (.mem (v 3) (.app (v 2) (v 4))))).imp .falsum)))

theorem regular_iff (ρ : ℕ → M) : regular.interpret h Fin.elim0 ρ ↔ MaterialIneffable.Regular h (ρ 0) := by
  simp only [regular,allIn,exIn,interpret,interpret_call,GraphFormula.interpret_function]
  simp [MaterialIneffable.Regular,SetTerm.interpret,Function.update]

def hereditary : SetFormula 0 := .ex 2 ((GraphFormula.transitive.call [v 2]).conj
  ((.mem (v 1) (v 2) : SetFormula 0).conj (small.call [v 0,v 2])))

theorem hereditary_iff (ρ : ℕ → M) : hereditary.interpret h Fin.elim0 ρ ↔ Hereditary h (ρ 0) (ρ 1) := by
  simp only [hereditary,interpret,interpret_call,GraphFormula.interpret_transitive,small_iff]
  simp [Hereditary,SetTerm.interpret,Function.update]

def hereditarySet : SetFormula 0 := .all 2 ((.mem (v 2) (v 1) : SetFormula 0).iff (hereditary.call [v 0,v 2]))

theorem hereditarySet_iff (ρ : ℕ → M) : hereditarySet.interpret h Fin.elim0 ρ ↔ ∀ z, r z (ρ 1) ↔ Hereditary h (ρ 0) z := by
  simp only [hereditarySet,interpret,interpret_call,hereditary_iff]
  simp [SetTerm.interpret,Function.update]

def inter : SetFormula 0 := .all 3 ((.mem (v 3) (v 2) : SetFormula 0).iff
  ((.mem (v 3) (v 0) : SetFormula 0).conj (.mem (v 3) (v 1))))

theorem inter_iff (ρ : ℕ → M) : inter.interpret h Fin.elim0 ρ ↔ ρ 2=h.interSet (ρ 0) (ρ 1) := by
  simp [inter,interpret,SetTerm.interpret,Function.update]
  exact ⟨fun m => h.extensional _ _ (fun z => (m z).trans h.mem_interSet.symm),fun e => e ▸ fun _ => h.mem_interSet⟩

def bounded : SetFormula 0 := exIn 2 (v 1) (subset.call [v 0,v 2])

theorem bounded_iff (ρ : ℕ → M) : bounded.interpret h Fin.elim0 ρ ↔ ∃ b, r b (ρ 1) ∧ SubsetOf r (ρ 0) b := by
  simp only [bounded,exIn,interpret,interpret_call,subset_iff]
  simp [SetTerm.interpret,Function.update]

def guessing : SetFormula 0 :=
  let internal := .all 2 ((subset.call [v 2,v 1]).imp ((cardinalLE.call [v 2,v 0]).imp
    ((bounded.call [v 2,v 1]).imp (exIn 3 (v 1) ((cardinalLE.call [v 3,v 0]).conj (subset.call [v 2,v 3]))))))
  let approx := allIn 3 (v 1) ((cardinalLE.call [v 3,v 0]).imp (exIn 4 (v 1) (inter.call [v 2,v 3,v 4])))
  let guess := .all 2 ((subset.call [v 2,v 1]).imp ((bounded.call [v 2,v 1]).imp
    (approx.imp (exIn 3 (v 1) (inter.call [v 3,v 1,v 2])))))
  .conj internal guess

set_option maxRecDepth 4000 in
theorem guessing_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    guessing.interpret h Fin.elim0 ρ ↔ Guessing N (ρ 1) := by
  simp only [guessing,allIn,exIn,interpret,interpret_call,subset_iff,cardinalLE_iff,bounded_iff,inter_iff]
  simp [SetTerm.interpret,Function.update,eq]
  constructor
  · rintro ⟨i,g⟩
    refine ⟨fun a s ca ⟨b,mb,ab⟩ => i a s ca b mb ab,?_⟩
    rintro a s ⟨b,mb,ab⟩ q
    obtain ⟨H,mH,eH⟩ := g a s b mb ab q
    exact ⟨H,mH,eH.symm⟩
  · intro u
    refine ⟨fun a s ca b mb ab => u.internal a s ca ⟨b,mb,ab⟩,?_⟩
    intro a s b mb ab q
    obtain ⟨H,mH,eH⟩ := u.guess a s ⟨b,mb,ab⟩ q
    exact ⟨H,mH,eH.symm⟩

def word : SetFormula 0 := exIn 3 (v 0) (AlgebraFormula.function.call [v 3,v 1,v 2])
def words : SetFormula 0 := .all 3 ((.mem (v 3) (v 2) : SetFormula 0).iff (word.call [v 0,v 1,v 3]))

theorem word_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    word.interpret h Fin.elim0 ρ ↔ r (ρ 2) (N.words (ρ 1)) := by
  simp only [word,exIn,interpret,interpret_call,GraphFormula.interpret_function]
  simp [SetTerm.interpret,Function.update,N.mem_words,eq]

theorem words_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    words.interpret h Fin.elim0 ρ ↔ ρ 2=N.words (ρ 1) := by
  simp only [words,interpret,interpret_call]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [word_iff h _ N,SetTerm.interpret,Function.update]
  exact ⟨fun m => h.extensional _ _ m,fun e => e ▸ fun _ => Iff.rfl⟩

end Cotorsion.GBC.ForcingOrder.ISPSyntax
