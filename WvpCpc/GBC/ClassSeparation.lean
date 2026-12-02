import WvpCpc.GBC.WilsonWords
import WvpCpc.GBC.DefinableClasses

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private theorem classSection_exists {C : Set M} (hc : C ∈ classes) (a X : M) : ∃ S, ∀ x, r x S ↔ r x X ∧ h.opair a x ∈ C := by
  obtain ⟨S,hs⟩ := h.separation _ ((ClassMap.pair h (h.classMap_const a) h.classMap_id).preimage h hc) X
  exact ⟨S,hs⟩

/-- Separation with a variable set parameter and an elementary class of pairs. -/
def classSection {C : Set M} (hc : C ∈ classes) (a X : M) := (h.classSection_exists hc a X).choose
theorem mem_classSection {C : Set M} (hc : C ∈ classes) {a X x : M} : r x (h.classSection hc a X) ↔ r x X ∧ h.opair a x ∈ C :=
  (h.classSection_exists hc a X).choose_spec x

theorem classMap_classSection {C : Set M} (hc : C ∈ classes) {a X : M → M} (ca : h.ClassMap a) (cX : h.ClassMap X) :
    h.ClassMap (fun i => h.classSection hc (a i) (X i)) := by
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 3 := .ex 2 (.ex 3 (AlgebraFormula.conjunction [
    .pred 0 (.pair (w 1) (w 2)),.pred 1 (.pair (w 1) (w 3)),
    .all 4 (.iff (.mem (w 4) (w 0)) (.conj (.mem (w 4) (w 3)) (.pred 2 (.pair (w 2) (w 4)))))]))
  let K := ![h.classGraph a,h.classGraph X,C]
  let σ : ℕ → Expr (Fin 2) := fun n => .var (if n = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula φ K (fun i => by fin_cases i <;> first | exact ca | exact cX | exact hc) σ Fin.elim0
  intro x s
  have G (g : M → M) (u v : M) : h.opair u v ∈ h.classGraph g ↔ v = g u := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [φ,K,σ,w,AlgebraFormula.conjunction,SetFormula.interpret,SetTerm.interpret,Function.update,G]
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans (h.mem_classSection hc).symm),fun e => e ▸ fun _ => h.mem_classSection hc⟩

include h in
theorem class_neg {C : Set M} (hc : C ∈ classes) : Cᶜ ∈ classes := by
  have H := h.comprehension ((Elementary.pred (k:=1) (n:=1) 0 0).neg) (fun _ => C) (fun _ => hc) Fin.elim0
  exact H

include h in
theorem class_conj {C D : Set M} (hc : C ∈ classes) (hd : D ∈ classes) : C ∩ D ∈ classes := by
  let p := (Elementary.pred (k:=2) (n:=1) 0 0).conj (.pred 1 0)
  have H := h.comprehension p ![C,D] (fun i => by fin_cases i <;> assumption) Fin.elim0
  have e : p.classOf r ![C,D] Fin.elim0 = C ∩ D := by ext z; simp [p,Elementary.classOf,Elementary.realize,Set.mem_def]; rfl
  exact e ▸ H

private theorem class_memPair : {p | r (h.second p) (h.first p)} ∈ classes := h.classMap_second.membership h h.classMap_first

def interSet (a b : M) := h.classSection h.class_memPair b a
def diffSet (a b : M) := h.classSection (h.class_neg h.class_memPair) b a
@[simp] theorem mem_interSet {a b x : M} : r x (h.interSet a b) ↔ r x a ∧ r x b := by simp [interSet,h.mem_classSection]
@[simp] theorem mem_diffSet {a b x : M} : r x (h.diffSet a b) ↔ r x a ∧ ¬r x b := by simp [diffSet,h.mem_classSection]
theorem classMap_interSet {a b : M → M} (ha : h.ClassMap a) (hb : h.ClassMap b) : h.ClassMap (fun z => h.interSet (a z) (b z)) :=
  h.classMap_classSection _ hb ha
theorem classMap_diffSet {a b : M → M} (ha : h.ClassMap a) (hb : h.ClassMap b) : h.ClassMap (fun z => h.diffSet (a z) (b z)) :=
  h.classMap_classSection _ hb ha

end
end Cotorsion.GBC.Model
