import WvpCpc.GBC.ReverseGraphSystem
import WvpCpc.GBC.WilsonWords

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

include h in
private theorem graphHoms_exist (X Y : M) : ∃ H, ∀ f, r f H ↔ IsGraphHom r X Y f := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := GraphFormula.hom.call [v 1,v 2,v 0]
  let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
  obtain ⟨H,eq⟩ := h.separate (φ.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![X,Y] (h.functions (h.first X) (h.first Y))
  refine ⟨H,fun f => ?_⟩
  have g : (φ.compile σ).realize r Fin.elim0 (Fin.cons f ![X,Y]) ↔ IsGraphHom r X Y f := by
    simp [SetFormula.realize_compile h,φ,SetFormula.interpret_call,SetTerm.interpret,σ,v]
    rfl
  rw [eq f,g]
  exact ⟨And.right,fun e => ⟨h.mem_functions.2 (e.values (h:=h)).1,e⟩⟩

def graphHoms (X Y : M) := (graphHoms_exist h X Y).choose

@[simp] theorem mem_graphHoms {X Y f : M} : r f (graphHoms h X Y) ↔ IsGraphHom r X Y f :=
  (graphHoms_exist h X Y).choose_spec f

theorem classMap_graphHoms {X Y : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) :
    h.ClassMap (fun t => graphHoms h (X t) (Y t)) := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 2 := .ex 2 (.ex 3 (AlgebraFormula.conjunction [
    .pred 0 (.pair (v 1) (v 2)),.pred 1 (.pair (v 1) (v 3)),
    .all 4 (.iff (.mem (v 4) (v 0)) (GraphFormula.hom.call [v 2,v 3,v 4]))]))
  let K := ![h.classGraph X,h.classGraph Y]
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i=0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula φ K (fun i => by fin_cases i <;> first | exact cx | exact cy) σ Fin.elim0
  intro t z
  have graph (g : M → M) (s u : M) : h.opair s u ∈ h.classGraph g ↔ u=g s := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [φ,K,σ,v,AlgebraFormula.conjunction,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update,graph]
  exact ⟨fun e => h.extensional _ _ (fun f => (e f).trans (mem_graphHoms h).symm),fun e => e ▸ fun _ => mem_graphHoms h⟩

end
end Cotorsion.GBC
