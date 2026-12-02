import WvpCpc.GBC.ISPSyntax

namespace Cotorsion.GBC.ForcingOrder
open Wilson Wilson.DirectedSet SetFormula PIDSyntax
open InverseSystem.Material (Expr)
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
namespace ISPSyntax
private abbrev v := Expr.var (A:=ℕ)

/-- Closure under a material function on the finite sequences from U. -/
def closed : SetFormula 0 := .all 3 ((word.call [v 0,v 1,v 3]).imp (subset.call [.app (v 2) (v 3),v 1]))

theorem closed_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    closed.interpret h Fin.elim0 ρ ↔ ∀ l, r l (N.words (ρ 1)) → SubsetOf r (h.value (ρ 2) l) (ρ 1) := by
  simp only [closed,interpret,interpret_call,subset_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [word_iff h _ N,SetTerm.interpret,Function.update]

/-- The parameters are ω, μ, A, p, and the club function f. -/
def hasModel : SetFormula 0 := .ex 5 (AlgebraFormula.conjunction [small.call [v 1,v 5],subset.call [v 5,v 2],.mem (v 3) (v 5),
  closed.call [v 0,v 5,v 4],guessing.call [v 0,v 5]])

set_option maxRecDepth 5000 in
theorem hasModel_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    hasModel.interpret h Fin.elim0 ρ ↔ ∃ U, Wilson.Small h (ρ 1) U ∧ SubsetOf r U (ρ 2) ∧ r (ρ 3) U ∧
      (∀ l, r l (N.words U) → SubsetOf r (h.value (ρ 4) l) U) ∧ Guessing N U := by
  simp only [hasModel,AlgebraFormula.conjunction,interpret,interpret_call,small_iff,subset_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [guessing_iff h _ N,closed_iff h _ N,SetTerm.interpret,Function.update]

/-- The club quantifier for A=H(θ). -/
def stationary : SetFormula 0 :=
  let values := allIn 7 (v 4) (small.call [v 1,.app (v 6) (v 7)])
  let witness := hasModel.call [v 0,v 1,v 2,v 3,v 6]
  let forF := .all 6 ((AlgebraFormula.function.call [v 4,v 5,v 6]).imp (values.imp witness))
  allIn 3 (v 2) (.all 4 ((words.call [v 0,v 2,v 4]).imp (.all 5 ((powerset.call [v 2,v 5]).imp forF))))

set_option maxRecDepth 5000 in
theorem stationary_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    stationary.interpret h Fin.elim0 ρ ↔ ∀ p, r p (ρ 2) → ∀ f, IsFunction r (N.words (ρ 2)) (h.powerSet (ρ 2)) f →
      (∀ l, r l (N.words (ρ 2)) → Wilson.Small h (ρ 1) (h.value f l)) →
      ∃ U, Wilson.Small h (ρ 1) U ∧ SubsetOf r U (ρ 2) ∧ r p U ∧
        (∀ l, r l (N.words U) → SubsetOf r (h.value f l) U) ∧ Guessing N U := by
  simp only [stationary,allIn,interpret,interpret_call,small_iff,GraphFormula.interpret_function,powerset_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [words_iff h _ N,hasModel_iff h _ N,SetTerm.interpret,Function.update]

def isp : SetFormula 0 :=
  let onHereditary := .all 3 ((hereditarySet.call [v 2,v 3]).imp (stationary.call [v 0,v 1,v 3]))
  .all 2 ((GraphFormula.ordinal.call [v 2]).imp ((initial.call [v 2]).imp ((regular.call [v 2]).imp
    ((subset.call [v 1,v 2]).imp onHereditary))))

set_option maxRecDepth 5000 in
theorem isp_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    isp.interpret h Fin.elim0 ρ ↔ ISP N (ρ 1) := by
  simp only [isp,interpret,interpret_call,GraphFormula.interpret_ordinal,initial_iff,regular_iff,subset_iff,hereditarySet_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [stationary_iff h _ N,SetTerm.interpret,Function.update,ISP]

/-- The lower bound ℵ₂ ≤ μ for an initial ordinal μ. -/
def aboveOmegaOne : SetFormula 0 := exIn 2 (v 1) (((GraphFormula.ordinal.call [v 2]).conj ((cardinalLE.call [v 2,v 0]).imp .falsum)))

theorem aboveOmegaOne_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) (om : OrdinalIn r (ρ 1)) :
    aboveOmegaOne.interpret h Fin.elim0 ρ ↔ r N.omegaOne (ρ 1) := by
  simp only [aboveOmegaOne,exIn,interpret,interpret_call,GraphFormula.interpret_ordinal,cardinalLE_iff]
  simp [SetTerm.interpret,Function.update,eq]
  constructor
  · rintro ⟨k,mk,ok,unc⟩
    rcases h.ordinal_trichotomy ok N.omegaOne_ordinal with lt|e|gt
    · exact (unc (N.countable_of_mem_omegaOne lt)).elim
    · exact e ▸ mk
    · exact om.1 _ mk _ gt
  · exact fun m => ⟨_,m,N.omegaOne_ordinal,N.omegaOne_uncountable⟩

def someISP : SetFormula 0 := .ex 2 (AlgebraFormula.conjunction [
  GraphFormula.ordinal.call [v 2],initial.call [v 2],regular.call [v 2],aboveOmegaOne.call [v 0,v 2],
  allIn 3 (v 2) (cardinalLE.call [v 3,v 1]),isp.call [v 0,v 2]])

def SomeISP (N : NaturalNumbers h) (κ : M) := ∃ μ, OrdinalIn r μ ∧ (∀ i, r i μ → ¬CardLE h μ i) ∧
  MaterialIneffable.Regular h μ ∧ r N.omegaOne μ ∧ (∀ i, r i μ → CardLE h i κ) ∧ ISP N μ

set_option maxRecDepth 5000 in
theorem someISP_iff (ρ : ℕ → M) (N : NaturalNumbers h) (eq : ρ 0=N.set) :
    someISP.interpret h Fin.elim0 ρ ↔ SomeISP h N (ρ 1) := by
  simp only [someISP,AlgebraFormula.conjunction,allIn,interpret,interpret_call,GraphFormula.interpret_ordinal,
    initial_iff,regular_iff,cardinalLE_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [isp_iff h _ N,SetTerm.interpret,Function.update,SomeISP]
  apply exists_congr
  intro μ
  apply and_congr_right
  intro om
  have e := aboveOmegaOne_iff h (fun i => [ρ 0,μ][i]?.getD (ρ 0)) N eq om
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr e Iff.rfl))

end ISPSyntax

def ispFormula : Elementary 0 2 := ISPSyntax.isp.compile fun n => .var (if n=0 then 0 else 1)

theorem realize_ispFormula (N : NaturalNumbers h) (μ : M) : ispFormula.realize r Fin.elim0 ![N.set,μ] ↔ ISP N μ :=
  (SetFormula.realize_compile h _ _ _ _).trans (ISPSyntax.isp_iff h _ N rfl)

/-- There is a regular μ with ℵ₂ ≤ μ ≤ |κ|⁺ satisfying ISP(μ). The parameters are ω and κ. -/
def someISPFormula : Elementary 0 2 := ISPSyntax.someISP.compile fun n => .var (if n=0 then 0 else 1)

theorem realize_someISPFormula (N : NaturalNumbers h) (κ : M) :
    someISPFormula.realize r Fin.elim0 ![N.set,κ] ↔ ISPSyntax.SomeISP h N κ :=
  (SetFormula.realize_compile h _ _ _ _).trans (ISPSyntax.someISP_iff h _ N rfl)

end Cotorsion.GBC.ForcingOrder
