import WvpCpc.GBC.ClassConditions

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

theorem ClassMap.membership {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) :
    {x | r (f x) (g x)} ∈ classes := by
  let p : Elementary 2 1 := .ex (.ex ((Elementary.relation 0 (Fin.succ (Fin.succ 0)) 1).conj ((Elementary.relation 1 (Fin.succ (Fin.succ 0)) 0).conj (.mem 1 0))))
  have H := h.comprehension p ![h.classGraph f,h.classGraph g] (fun i => by fin_cases i <;> first | exact hf | exact hg) Fin.elim0
  convert H using 1
  ext x
  simp only [p,Elementary.classOf,Set.mem_setOf_eq,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,
    Elementary.realize,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.cons_zero,Fin.cons_succ,h.rel_classGraph]
  change r (f x) (g x) ↔ ∃ a b, a = f x ∧ Rel r (h.classGraph g) x b ∧ r a b
  simp [h.rel_classGraph]

theorem all_pairs_class {S : Set M} (hs : S ∈ classes) : {x | ∀ y, h.opair x y ∈ S} ∈ classes := by
  let p : Elementary 1 1 := .all (.relation 0 1 0)
  have H := h.comprehension p (fun _ => S) (fun _ => hs) Fin.elim0
  simpa [p,Elementary.classOf,Elementary.realize,h.rel_iff] using H

theorem elementary_class {k n : ℕ} (p : Elementary k n) {K : Fin k → Set M} (hK : ∀ i, K i ∈ classes)
    (v : Fin n → M → M) (hv : ∀ i, h.ClassMap (v i)) :
    {x | p.realize r K (fun i => v i x)} ∈ classes := by
  induction p with
  | falsum => exact h.comprehension (.falsum : Elementary 0 1) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  | eq i j => exact (hv i).equalizer h (hv j)
  | mem i j => exact (hv i).membership h (hv j)
  | pred i j => exact (hv j).preimage h (hK i)
  | imp p q hp hq =>
    let D := ![{x | p.realize r K (fun i => v i x)},{x | q.realize r K (fun i => v i x)}]
    exact h.comprehension ((Elementary.pred 0 0).imp (.pred 1 0) : Elementary 2 1) D
      (fun i => by fin_cases i <;> first | exact hp v hv | exact hq v hv) Fin.elim0
  | all p ih =>
    let w : Fin (_+1) → M → M := Fin.cons h.second (fun i x => v i (h.first x))
    have cls := ih w (fun i => Fin.cases h.classMap_second (fun j => h.classMap_first.comp h (hv j)) i)
    have H := h.all_pairs_class cls
    convert H using 1
    ext x
    change (∀ y, p.realize r K (Fin.cons y (fun i => v i x))) ↔ ∀ y, p.realize r K (fun j => w j (h.opair x y))
    have e (y : M) : (fun j => w j (h.opair x y)) = Fin.cons y (fun i => v i x) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [w]
    simp only [e]

/-- An elementary predicate may take any finite tuple of class functions as its arguments. -/
theorem formula_class {k n : ℕ} (p : SetFormula k) {K : Fin k → Set M} (hK : ∀ i, K i ∈ classes)
    (v : Fin (n+1) → M → M) (hv : ∀ i, h.ClassMap (v i)) :
    {x | p.interpret h K (fun i => v (Fin.ofNat' (n+1) i) x)} ∈ classes := by
  let σ (i : ℕ) : Expr (Fin (n+1)) := .var (Fin.ofNat' (n+1) i)
  have H := h.elementary_class (p.compile σ) hK v hv
  convert H using 1
  ext x
  exact (SetFormula.realize_compile h K p σ (fun j => v j x)).symm

end Cotorsion.GBC.Model
