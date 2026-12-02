import WvpCpc.GBC.SetFormula
import WvpCpc.GBC.AlgebraFormulas

namespace Cotorsion.GBC.GraphFormula
open SetFormula InverseSystem.Material
universe u
variable {k : ℕ}
private abbrev v := Expr.var (A := ℕ)

def transitive : SetFormula k := SetFormula.allIn 1 (v 0) (SetFormula.allIn 2 (v 1) (.mem (v 2) (v 0)))
def ordinal : SetFormula k := .conj (transitive.call [v 0]) (SetFormula.allIn 1 (v 0) (transitive.call [v 1]))
def graph : SetFormula k :=
  .ex 1 (.ex 2 (.conj (.eq (v 0) (.pair (v 1) (v 2))) (SetFormula.allIn 3 (v 2)
    (SetFormula.exIn 4 (v 1) (SetFormula.exIn 5 (v 1) (.eq (v 3) (.pair (v 4) (v 5))))))))

def hom : SetFormula k :=
  let entry (g x y : ℕ) : SetFormula k := .mem (.pair (v x) (v y)) (v g)
  .ex 3 (.ex 4 (.ex 5 (.ex 6 (AlgebraFormula.conjunction [
    .eq (v 0) (.pair (v 3) (v 4)), .eq (v 1) (.pair (v 5) (v 6)),
    AlgebraFormula.function.call [v 3,v 5,v 2],
    .all 7 (.all 8 (.all 9 (.all 10 (.imp (entry 4 7 8) (.imp (entry 2 7 9) (.imp (entry 2 8 10) (entry 6 9 10))))))) ]))))

/-- The graph formulation of the failure of WVP, with one class parameter for the diagram. -/
def reverseDiagram : SetFormula 1 :=
  let entry (x y : ℕ) : SetFormula 1 := .pred 0 (.pair (v x) (v y))
  AlgebraFormula.conjunction [
    .all 0 (.imp (.pred 0 (v 0)) (.ex 1 (.ex 2 (AlgebraFormula.conjunction [ordinal.call [v 1],graph.call [v 2],.eq (v 0) (.pair (v 1) (v 2))])))),
    .all 0 (.imp (ordinal.call [v 0]) (.ex 1 (.conj (entry 0 1) (.all 2 (.imp (entry 0 2) (.eq (v 2) (v 1))))))),
    .all 0 (.all 1 (.all 2 (.all 3 (.imp (entry 0 2) (.imp (entry 1 3) (.conj
      (.iff (.disj (.mem (v 0) (v 1)) (.eq (v 0) (v 1))) (.ex 4 (hom.call [v 3,v 2,v 4])))
      (.all 4 (.all 5 (.imp (hom.call [v 3,v 2,v 4]) (.imp (hom.call [v 3,v 2,v 5]) (.eq (v 4) (v 5))))))))))))]

variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes) (K : Fin k → Set M) (ρ : ℕ → M)

@[simp] theorem interpret_transitive : transitive.interpret h K ρ ↔ TransitiveSet r (ρ 0) := by
  simp [transitive,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,TransitiveSet,Function.update]

@[simp] theorem interpret_ordinal : ordinal.interpret h K ρ ↔ OrdinalIn r (ρ 0) := by
  simp [ordinal,SetFormula.allIn,SetFormula.interpret,SetFormula.call,SetTerm.interpret,OrdinalIn,Function.update]

@[simp] theorem interpret_graph : graph.interpret h K ρ ↔ IsGraph r (ρ 0) := by
  simp [graph,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,IsGraph,GraphOn,h.ordered_iff,Function.update]

@[simp] theorem interpret_function : AlgebraFormula.function.interpret h K ρ ↔ IsFunction r (ρ 0) (ρ 1) (ρ 2) := by
  simp [AlgebraFormula.function,AlgebraFormula.functionTo,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,
    SetTerm.interpret,AlgebraFormula.var,Function.update,IsFunction,h.ordered_iff,h.graphEntry_iff,ExistsUnique]

@[simp] theorem interpret_hom : hom.interpret h K ρ ↔ IsGraphHom r (ρ 0) (ρ 1) (ρ 2) := by
  simp [hom,AlgebraFormula.conjunction,SetFormula.call,SetFormula.interpret,SetTerm.interpret,Function.update,
    IsGraphHom,h.ordered_iff,h.graphEntry_iff]

@[simp] theorem interpret_diagram (D : Set M) : reverseDiagram.interpret h (fun _ => D) ρ ↔ IsReverseOrdinalDiagram r D := by
  simp [reverseDiagram,AlgebraFormula.conjunction,SetFormula.call,SetFormula.interpret,SetTerm.interpret,Function.update,
    IsReverseOrdinalDiagram,h.ordered_iff,h.rel_iff,ExistsUnique,and_assoc]

end Cotorsion.GBC.GraphFormula

namespace Cotorsion.GBC
universe u

/-- The elementary diagram predicate for the single class parameter in WVP. -/
def reverseDiagramSentence : Elementary 1 0 := .all (GraphFormula.reverseDiagram.compile (fun _ => .var 0))

def SatisfiesWVP {M : Type u} (r : M → M → Prop) (classes : Set (Set M)) : Prop :=
  ¬ ∃ D ∈ classes, reverseDiagramSentence.realize r (fun _ => D) Fin.elim0

/-- The class-theoretic WVP sentence agrees with the material graph definition in every GBC model. -/
theorem satisfiesWVP_iff {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes) :
    SatisfiesWVP r classes ↔ ModelWVP r classes := by
  have he (D : Set M) : reverseDiagramSentence.realize r (fun _ => D) Fin.elim0 ↔ IsReverseOrdinalDiagram r D := by
    change (∀ x : M, (GraphFormula.reverseDiagram.compile _).realize _ _ (Fin.cons x Fin.elim0)) ↔ _
    simp only [SetFormula.realize_compile h,GraphFormula.interpret_diagram]
    exact ⟨fun w => w h.emptySet,fun w _ => w⟩
  simp [SatisfiesWVP,ModelWVP,he]

end Cotorsion.GBC
