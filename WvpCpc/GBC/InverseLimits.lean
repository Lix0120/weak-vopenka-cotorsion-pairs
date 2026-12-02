import WvpCpc.GBC.FunctionComprehension

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes)
noncomputable section

/-- A common bound for the elements of the values of a set-indexed family. -/
def familyUnion (U : M) := h.unionSet (h.unionSet (h.unionSet U))

theorem mem_familyUnion {U i x : M} (hx : r x (h.value U i)) : r x (h.familyUnion U) := by
  obtain ⟨b,hb,hx'⟩ := (h.valueOf_iff.2 (rfl : h.value U i = h.value U i) x).1 hx
  exact (h.mem_unionSet _ _).2 ⟨b,(h.mem_unionSet _ _).2 ⟨h.upair i b,(h.mem_unionSet _ _).2
    ⟨h.opair i b,h.graphEntry_iff.1 hb,h.mem_upair.2 (Or.inr rfl)⟩,h.mem_upair.2 (Or.inr rfl)⟩,hx'⟩

/-- The maps indexed by (i,j) have source U(j) and target U(i). -/
def Compatible (I U E P t : M) : Prop :=
  (∀ i, r i I → r (h.value t i) (h.value U i)) ∧
  ∀ i, r i I → ∀ j, r j I → r (h.opair i j) E →
    h.value (h.value P (h.opair i j)) (h.value t j) = h.value t i

private def compatibleFormula : SetFormula 0 :=
  let v := Expr.var (A := ℕ)
  (SetFormula.allIn 6 (v 1) (.mem (.app (v 0) (v 6)) (.app (v 2) (v 6)))).conj
    (SetFormula.allIn 6 (v 1) (SetFormula.allIn 7 (v 1)
      ((SetFormula.mem (.pair (v 6) (v 7)) (v 3)).imp
        (.eq (.app (.app (v 4) (.pair (v 6) (v 7))) (.app (v 0) (v 7))) (.app (v 0) (v 6))))))

private theorem compatible_iff (v : ℕ → M) :
    compatibleFormula.interpret h Fin.elim0 v ↔ h.Compatible (v 1) (v 2) (v 3) (v 4) (v 0) := by
  simp [compatibleFormula,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Compatible,Function.update]

include h in
private theorem sections_exists (I U E P : M) :
    ∃ S, ∀ t, r t S ↔ IsFunction r I (h.familyUnion U) t ∧ h.Compatible I U E P t := by
  let σ : ℕ → Expr (Fin 5) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4)
  obtain ⟨S,hS⟩ := h.separate (compatibleFormula.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![I,U,E,P] (h.functions I (h.familyUnion U))
  exact ⟨S,fun t => (hS t).trans (and_congr h.mem_functions ((SetFormula.realize_compile h _ _ _ _).trans (h.compatible_iff _)))⟩

def sections (I U E P : M) := (h.sections_exists I U E P).choose

theorem mem_sections {I U E P t : M} :
    r t (h.sections I U E P) ↔ IsFunction r I (h.familyUnion U) t ∧ h.Compatible I U E P t :=
  (h.sections_exists I U E P).choose_spec t

theorem section_ext {I U E P s t : M} (hs : r s (h.sections I U E P)) (ht : r t (h.sections I U E P))
    (e : ∀ i, r i I → h.value s i = h.value t i) : s = t :=
  h.function_ext (h.mem_sections.1 hs).1 (h.mem_sections.1 ht).1 e

/-- A cone with set-coded legs on an internal set-indexed diagram. -/
def IsSetCone (I U E P X F : M) : Prop :=
  (∀ i, r i I → IsFunction r X (h.value U i) (h.value F i)) ∧
  ∀ i, r i I → ∀ j, r j I → r (h.opair i j) E → ∀ x, r x X →
    h.value (h.value P (h.opair i j)) (h.value (h.value F j) x) = h.value (h.value F i) x

def Lifts (I F x y : M) := ∀ i, r i I → h.value y i = h.value (h.value F i) x

private theorem lifts_mem (I F : M) :
    {z | ∃ x y, z = h.opair x y ∧ h.Lifts I F x y} ∈ classes := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .allIn 4 (v 2) (.eq (.app (v 0) (v 4)) (.app (.app (v 3) (v 4)) (v 1)))
  let σ : ℕ → Expr (Fin 4) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3)
  apply h.graph_of_formula p Fin.elim0 (fun i => Fin.elim0 i) σ ![I,F]
  intro x y
  simp [p,v,σ,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,Lifts]
  rfl

/-- The inverse limit of an internal set-indexed diagram satisfies the universal property for internal cones. -/
theorem existsUnique_limitLift {I U E P X F : M} (hc : h.IsSetCone I U E P X F) :
    ∃! g, IsFunction r X (h.sections I U E P) g ∧ ∀ x, r x X → h.Lifts I F x (h.value g x) := by
  have point (x : M) (hx : r x X) : ∃! y, r y (h.sections I U E P) ∧ h.Lifts I F x y := by
    let t : Expr (Fin 3) := .app (.app (.var 1) (.var 0)) (.var 2)
    obtain ⟨s,hs,es⟩ := h.map_of_term t ![F,x] I (h.familyUnion U) (fun i hi =>
      h.mem_familyUnion (h.value_mem (hc.1 i hi) hx))
    change ∀ i, r i I → h.value s i = h.value (h.value F i) x at es
    have H : r s (h.sections I U E P) := h.mem_sections.2 ⟨hs,fun i hi => es i hi ▸ h.value_mem (hc.1 i hi) hx,
      fun i hi j hj he => by rw [es i hi,es j hj]; exact hc.2 i hi j hj he x hx⟩
    exact ⟨s,⟨H,es⟩,fun y hy => h.section_ext hy.1 H (fun i hi => (hy.2 i hi).trans (es i hi).symm)⟩
  obtain ⟨g,hg,eg⟩ := h.map_of_relation X (h.sections I U E P) (h.lifts_mem I F) point
  refine ⟨g,⟨hg,eg⟩,fun g' hg' => h.function_ext hg'.1 hg (fun x hx => ?_)⟩
  exact (point x hx).unique ⟨h.value_mem hg'.1 hx,hg'.2 x hx⟩ ⟨h.value_mem hg hx,eg x hx⟩

/-- Each projection is a set graph in the model. -/
theorem exists_projection {I U E P i : M} (hi : r i I) :
    ∃ p, IsFunction r (h.sections I U E P) (h.value U i) p ∧ ∀ s, r s (h.sections I U E P) → h.value p s = h.value s i := by
  let t : Expr (Fin 2) := .app (.var 0) (.var 1)
  exact h.map_of_term t ![i] _ _ (fun s hs => (h.mem_sections.1 hs).2.1 i hi)

end
end Model
end Cotorsion.GBC
