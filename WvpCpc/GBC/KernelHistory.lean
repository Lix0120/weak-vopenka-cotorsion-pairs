import WvpCpc.GBC.KernelLimits

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

namespace Model
variable (h)

theorem ClassMap.table_params {f p d : M → M} (hf : h.ClassMap f) (hp : h.ClassMap p) (hd : h.ClassMap d) :
    h.ClassMap (fun x => h.table f hf (p x) (d x)) := by
  let g (z : M) := f (h.opair (h.first (h.first z)) (h.second z))
  have hg : h.ClassMap g := ((h.classMap_first.comp h h.classMap_first).pair h h.classMap_second).comp h hf
  have H := (hp.pair h hd).comp h (Model.ClassMap.table h hg h.classMap_second)
  have e : (fun z => h.table g hg z (h.second z)) ∘ (fun x => h.opair (p x) (d x)) = fun x => h.table f hf (p x) (d x) := by
    funext x
    apply h.extensional
    intro z
    simp [Function.comp,h.mem_table,g]
  exact e ▸ H

theorem classMap_restrictBin {f A B : M → M} (hf : h.ClassMap f) (hA : h.ClassMap A) (hB : h.ClassMap B) :
    h.ClassMap (fun z => h.restrictBin (f z) (A z) (B z)) := by
  let g (p : M) := h.restrict (h.value (h.first (h.first p)) (h.second p)) (h.second (h.first p))
  have hg : h.ClassMap g := h.classMap_restrict (Model.ClassMap.apply h (h.classMap_first.comp h h.classMap_first) h.classMap_second)
    (h.classMap_first.comp h h.classMap_second)
  exact hg.table_params h (hf.pair h hB) hA

end Model

namespace InternalModule
variable {R : RingFields M}

/-- The kernel carriers of a class of homomorphisms form an internal class. -/
theorem classMap_kernelCarrier {V z f : M → M} (hV : h.ClassMap V) (hz : h.ClassMap z) (hf : h.ClassMap f) :
    h.ClassMap (fun x => kernelCarrier h (V x) (z x) (f x)) := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 3 := .ex 2 (.ex 3 (.ex 4 (AlgebraFormula.conjunction [
    .pred 0 (.pair (v 1) (v 2)),.pred 1 (.pair (v 1) (v 3)),.pred 2 (.pair (v 1) (v 4)),
    .all 5 (.iff (.mem (v 5) (v 0)) (.conj (.mem (v 5) (v 2)) (.eq (.app (v 4) (v 5)) (v 3))))])))
  let K := ![h.classGraph V,h.classGraph z,h.classGraph f]
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula p K (fun i => by fin_cases i <;> first | exact hV | exact hz | exact hf) σ Fin.elim0
  intro x y
  have pairMem (g : M → M) (a b : M) : h.opair a b ∈ h.classGraph g ↔ b = g a := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,AlgebraFormula.conjunction,SetFormula.interpret,SetTerm.interpret,Function.update,v,σ,K,pairMem]
  exact ⟨fun E => h.extensional _ _ (fun t => (E t).trans (mem_kernelCarrier h).symm),fun e => e ▸ fun _ => mem_kernelCarrier h⟩

namespace Diagram.IsRecursion
variable {C : Fin 2 → Set M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
include T

theorem objectField_class (k : Fin 4) : h.ClassMap (fun a => towerObject h G a k) := by
  have O := T.nodeMap_class.comp h h.classMap_first
  fin_cases k
  · exact (O.comp h h.classMap_first).comp h h.classMap_first
  · exact (O.comp h h.classMap_first).comp h h.classMap_second
  · exact (O.comp h h.classMap_second).comp h h.classMap_first
  · exact (O.comp h h.classMap_second).comp h h.classMap_second

theorem rootArrow_class : h.ClassMap (rootArrow h G X₀) := by
  have H := ((h.classMap_const h.emptySet).pair h h.classMap_id).comp h T.bonding_class
  have eqv : (fun p => towerMap h G (h.first p) (h.second p)) ∘ (fun a => h.opair h.emptySet (id a)) = fun a => towerMap h G h.emptySet a := by
    funext a; simp [Function.comp]
  rw [eqv] at H
  exact Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const h.emptySet)) (h.classMap_const _) H

theorem kernelField_class (k : Fin 4) : h.ClassMap (fun a => stageKernel h R G X₀ a k) := by
  have K := classMap_kernelCarrier (T.objectField_class 0) (h.classMap_const (X₀ 1)) T.rootArrow_class
  fin_cases k
  · exact K
  · exact T.objectField_class 1
  · exact h.classMap_restrictBin (T.objectField_class 2) K K
  · exact h.classMap_restrictBin (T.objectField_class 3) (h.classMap_const (R 0)) K

theorem kernelBonding_class : h.ClassMap (fun p => kernelMap h R G X₀ (h.first p) (h.second p)) :=
  h.classMap_restrict T.bonding_class (h.classMap_second.comp h (T.kernelField_class 0))

private def kernelRowValue (p : M) := kernelMap h R G X₀ (h.second p) (h.first p)
omit T in
private theorem kernelRowValue_eq {h : Model r classes} {R : RingFields M} {G : Set M} {X₀ : Fields M} (i j : M) :
    kernelRowValue (h:=h) (R:=R) (G:=G) (X₀:=X₀) (h.opair i j) = kernelMap h R G X₀ j i := by simp [kernelRowValue]

private theorem kernelRowValue_class : h.ClassMap (kernelRowValue (h:=h) (R:=R) (G:=G) (X₀:=X₀)) := by
  have H := (h.classMap_second.pair h h.classMap_first).comp h T.kernelBonding_class
  have ee : (fun p => kernelMap h R G X₀ (h.first p) (h.second p)) ∘ (fun z => h.opair (h.second z) (h.first z)) = kernelRowValue (h:=h) (R:=R) (G:=G) (X₀:=X₀) := by
    funext z
    simp [kernelRowValue,Function.comp]
  exact ee ▸ H

def kernelRow (a : M) := h.table kernelRowValue T.kernelRowValue_class a a
theorem kernelRow_value {a i : M} (hi : r i a) : h.value (T.kernelRow a) i = kernelMap h R G X₀ i a := by
  simp [kernelRow,h.table_val _ _ _ _ hi,kernelRowValue_eq]

/-- The objects and all earlier bonding maps of the kernel cofiltration form an internal class. -/
theorem kernelNode_class : h.ClassMap (fun a => node h (stageKernel h R G X₀ a) (T.kernelRow a)) :=
  (((T.kernelField_class 0).pair h (T.kernelField_class 1)).pair h ((T.kernelField_class 2).pair h (T.kernelField_class 3))).pair h
    (Model.ClassMap.table h T.kernelRowValue_class h.classMap_id)

theorem kernelHistory (a : M) : ∃ s, h.domain s = a ∧ ∀ i, r i a → h.value s i = node h (stageKernel h R G X₀ i) (T.kernelRow i) := by
  obtain ⟨_,s,hs,ev,_⟩ := T.kernelNode_class.onSet h a
  exact ⟨s,h.domain_of_function hs,ev⟩

end Diagram.IsRecursion
end InternalModule
end
end Cotorsion.GBC
