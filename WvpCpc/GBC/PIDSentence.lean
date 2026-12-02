import WvpCpc.GBC.PIDIdeal
import WvpCpc.GBC.PIDFormulaForcing

namespace Cotorsion.GBC.ForcingOrder
open Wilson Wilson.DirectedSet
open InverseSystem.Material (Expr)
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
namespace PIDSyntax
open SetFormula
private abbrev v := Expr.var (A := ℕ)

def subset : SetFormula 0 := SetFormula.allIn 2 (v 0) (.mem (v 2) (v 1))

theorem subset_iff (ρ : ℕ → M) : subset.interpret h Fin.elim0 ρ ↔ SubsetOf r (ρ 0) (ρ 1) := by
  simp [subset,SubsetOf,SetFormula.allIn,interpret,SetTerm.interpret,Function.update]

def cardinalLE : SetFormula 0 := .ex 2 ((AlgebraFormula.function.call [v 0,v 1,v 2]).conj
  (SetFormula.allIn 3 (v 0) (SetFormula.allIn 4 (v 0) ((.eq (.app (v 2) (v 3)) (.app (v 2) (v 4)) : SetFormula 0).imp (.eq (v 3) (v 4))))))

theorem cardinalLE_iff (ρ : ℕ → M) : cardinalLE.interpret h Fin.elim0 ρ ↔ CardLE h (ρ 0) (ρ 1) := by
  simp only [cardinalLE,interpret_call,GraphFormula.interpret_function,SetFormula.allIn,interpret,SetTerm.interpret]
  simp [Function.update]
  exact ⟨fun ⟨f,ff,inj⟩ => ⟨f,ff,inj⟩,fun ⟨f,ff,inj⟩ => ⟨f,ff,inj⟩⟩

def finite : SetFormula 0 := SetFormula.exIn 2 (v 0) (cardinalLE.call [v 1,v 2])

theorem finite_iff (ρ : ℕ → M) (N : NaturalNumbers h) (e : ρ 0=N.set) :
    finite.interpret h Fin.elim0 ρ ↔ N.IsFinite (ρ 1) := by
  simp only [finite,SetFormula.exIn,interpret,interpret_call,cardinalLE_iff]
  simp [SetTerm.interpret,Function.update,e]
  constructor
  · rintro ⟨n,mn,i⟩
    exact (N.finite_nat mn).of_cardLE N i
  · rintro ⟨n,mn,_,_,surj⟩
    obtain ⟨f,inj,_⟩ := surj.section_injection
    exact ⟨n,mn,f,inj⟩

def unionPair : SetFormula 0 := .all 3 ((.mem (v 3) (v 2) : SetFormula 0).iff
  ((.mem (v 3) (v 0) : SetFormula 0).disj (.mem (v 3) (v 1))))

theorem unionPair_iff (ρ : ℕ → M) : unionPair.interpret h Fin.elim0 ρ ↔ ρ 2=h.unionPair (ρ 0) (ρ 1) := by
  simp [unionPair,interpret,SetTerm.interpret,Function.update]
  exact ⟨fun E => h.extensional _ _ (fun z => (E z).trans h.mem_unionPair.symm),fun e => e ▸ fun _ => h.mem_unionPair⟩

def difference : SetFormula 0 := .all 3 ((.mem (v 3) (v 2) : SetFormula 0).iff
  ((.mem (v 3) (v 0) : SetFormula 0).conj ((.mem (v 3) (v 1) : SetFormula 0).imp .falsum)))

theorem difference_iff (ρ : ℕ → M) : difference.interpret h Fin.elim0 ρ ↔ ρ 2=h.diffSet (ρ 0) (ρ 1) := by
  simp [difference,interpret,SetTerm.interpret,Function.update]
  exact ⟨fun E => h.extensional _ _ (fun z => (E z).trans h.mem_diffSet.symm),fun e => e ▸ fun _ => h.mem_diffSet⟩

def powerset : SetFormula 0 := .all 2 ((.mem (v 2) (v 1) : SetFormula 0).iff (subset.call [v 2,v 0]))

theorem powerset_iff (ρ : ℕ → M) : powerset.interpret h Fin.elim0 ρ ↔ ρ 1=h.powerSet (ρ 0) := by
  simp only [powerset,interpret,interpret_call,subset_iff]
  simp [SetTerm.interpret,Function.update]
  exact ⟨fun E => h.extensional _ _ (fun z => (E z).trans (h.mem_powerSet _ _).symm),fun e => e ▸ fun _ => h.mem_powerSet _ _⟩

def FiniteIn (w a : M) := ∃ n, r n w ∧ CardLE h a n

theorem finiteIn_iff (ρ : ℕ → M) :
    finite.interpret h Fin.elim0 ρ ↔ FiniteIn h (ρ 0) (ρ 1) := by
  simp only [finite,SetFormula.exIn,interpret,interpret_call,cardinalLE_iff]
  simp [SetTerm.interpret,Function.update,FiniteIn]

theorem finiteIn_nat (N : NaturalNumbers h) (a : M) : FiniteIn h N.set a ↔ N.IsFinite a := by
  let ρ (i : ℕ) := if i=0 then N.set else a
  simpa [ρ] using ((finiteIn_iff h ρ).symm.trans (finite_iff h ρ N (by simp [ρ])))

def ideal : SetFormula 0 := AlgebraFormula.conjunction [
  SetFormula.allIn 3 (v 2) (subset.call [v 3,v 1]),
  SetFormula.allIn 3 (v 2) (cardinalLE.call [v 3,v 0]),
  .all 3 ((subset.call [v 3,v 1]).imp ((finite.call [v 0,v 3]).imp (.mem (v 3) (v 2)))),
  .all 3 (.all 4 ((subset.call [v 3,v 4]).imp ((.mem (v 4) (v 2) : SetFormula 0).imp (.mem (v 3) (v 2))))),
  SetFormula.allIn 3 (v 2) (SetFormula.allIn 4 (v 2) (.ex 5 ((unionPair.call [v 3,v 4,v 5]).conj (.mem (v 5) (v 2))))),
  .all 3 ((AlgebraFormula.function.call [v 0,v 2,v 3]).imp (SetFormula.exIn 4 (v 2)
    (SetFormula.allIn 5 (v 0) (.ex 6 ((difference.call [.app (v 3) (v 5),v 4,v 6]).conj (finite.call [v 0,v 6]))))))]

set_option maxRecDepth 4000 in
theorem ideal_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    ideal.interpret h Fin.elim0 ρ ↔ PIdeal N (ρ 1) (ρ 2) := by
  simp only [ideal,AlgebraFormula.conjunction,SetFormula.allIn,SetFormula.exIn,interpret,interpret_call,
    subset_iff,cardinalLE_iff,finiteIn_iff,unionPair_iff,GraphFormula.interpret_function,difference_iff]
  simp [SetTerm.interpret,Function.update,eq,finiteIn_nat]
  constructor
  · rintro ⟨sub,cnt,fin,lower,union,diag⟩
    exact ⟨fun x mx => (h.mem_powerSet _ _).2 (sub x mx),cnt,fin,lower,union,diag⟩
  · intro I
    exact ⟨fun x mx => (h.mem_powerSet _ _).1 (I.typed x mx),I.countable,I.finite,I.lower,I.union,I.diagonal⟩

def dichotomy : SetFormula 0 :=
  let large := (cardinalLE.call [v 3,v 0]).imp .falsum
  let countableSubsets : SetFormula 0 := .all 4 ((subset.call [v 4,v 3]).imp ((cardinalLE.call [v 4,v 0]).imp (.mem (v 4) (v 2))))
  let homogeneous : SetFormula 0 := .ex 3 ((subset.call [v 3,v 1]).conj (large.conj countableSubsets))
  let cover := SetFormula.allIn 5 (v 1) (SetFormula.exIn 6 (v 0) (.mem (v 5) (.app (v 3) (v 6))))
  let orth := SetFormula.allIn 5 (v 0) (.all 6 ((subset.call [v 6,.app (v 3) (v 5)]).imp
    ((.mem (v 6) (v 2) : SetFormula 0).imp (finite.call [v 0,v 6]))))
  let byOrthogonalSets : SetFormula 0 := .ex 3 (.ex 4 ((powerset.call [v 1,v 4]).conj
    ((AlgebraFormula.function.call [v 0,v 4,v 3]).conj (cover.conj orth))))
  .all 2 (ideal.imp (SetFormula.disj homogeneous byOrthogonalSets))

set_option maxRecDepth 5000 in
theorem dichotomy_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    dichotomy.interpret h Fin.elim0 ρ ↔ PID N (ρ 1) := by
  change (∀ J, ideal.interpret h Fin.elim0 (Function.update ρ 2 J) → _) ↔ _
  have ii (J : M) := ideal_iff h (Function.update ρ 2 J) N (by simpa [Function.update] using eq)
  simp only [dichotomy,interpret,ii,SetFormula.allIn,SetFormula.exIn,interpret_call,
    subset_iff,cardinalLE_iff,powerset_iff,GraphFormula.interpret_function,finiteIn_iff]
  simp [SetTerm.interpret,Function.update,eq,finiteIn_nat,PID]

end PIDSyntax

private def binaryFormula (φ : SetFormula 0) : Elementary 0 2 :=
  φ.compile fun n => .var (if n=0 then 0 else 1)

/-- The P-ideal dichotomy on D, with parameters ω and D. -/
def pidFormula := binaryFormula PIDSyntax.dichotomy

theorem realize_pidFormula (N : NaturalNumbers h) (D : M) :
    pidFormula.realize r Fin.elim0 ![N.set,D] ↔ PID N D :=
  (SetFormula.realize_compile h _ _ _ _).trans (PIDSyntax.dichotomy_iff h _ N rfl)

/-- The first parameter has cardinality at most the second. -/
def cardinalLEFormula := binaryFormula PIDSyntax.cardinalLE

theorem realize_cardinalLEFormula (A B : M) :
    cardinalLEFormula.realize r Fin.elim0 ![A,B] ↔ CardLE h A B :=
  (SetFormula.realize_compile h _ _ _ _).trans (PIDSyntax.cardinalLE_iff h _)

def uncountableFormula : Elementary 0 2 := cardinalLEFormula.imp .falsum

theorem realize_uncountableFormula (A B : M) :
    uncountableFormula.realize r Fin.elim0 ![A,B] ↔ ¬CardLE h A B := by
  change (cardinalLEFormula.realize r Fin.elim0 ![A,B] → False) ↔ _
  rw [realize_cardinalLEFormula h]

/-- The P-ideal dichotomy, with parameter ω. -/
def pidAllFormula : Elementary 0 1 := (SetFormula.all 1 PIDSyntax.dichotomy).compile fun _ => .var 0

theorem realize_pidAllFormula (N : NaturalNumbers h) :
    pidAllFormula.realize r Fin.elim0 ![N.set] ↔ ∀ D, PID N D := by
  rw [pidAllFormula,SetFormula.realize_compile h]
  change (∀ D, PIDSyntax.dichotomy.interpret h Fin.elim0 (Function.update (fun _ => N.set) 1 D)) ↔ _
  apply forall_congr'
  intro D
  simpa [Function.update] using PIDSyntax.dichotomy_iff h
    (Function.update (fun _ => N.set) 1 D) N (by simp [Function.update])

end Cotorsion.GBC.ForcingOrder
