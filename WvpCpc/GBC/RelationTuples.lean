import WvpCpc.GBC.WilsonStageRestrictions

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

theorem classMap_product {A B : M → M} (ca : h.ClassMap A) (cb : h.ClassMap B) :
    h.ClassMap (fun x => h.product (A x) (B x)) := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 2 := .ex 2 (.ex 3 (.conj (.pred 0 (.pair (v 1) (v 2)))
    (.conj (.pred 1 (.pair (v 1) (v 3))) (.all 4 (.iff (.mem (v 4) (v 0))
      (.exIn 5 (v 2) (.exIn 6 (v 3) (.eq (v 4) (.pair (v 5) (v 6))))))))))
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula p ![h.classGraph A,h.classGraph B] (fun i => by fin_cases i <;> assumption) σ Fin.elim0
  intro x y
  have g (f : M → M) (a b : M) : h.opair a b ∈ h.classGraph f ↔ b = f a := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,σ,v,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,Function.update,g]
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans h.mem_product.symm),fun e => e ▸ fun _ => h.mem_product⟩

def tupleCode : {d : ℕ} → (Fin d → M) → M
  | 0, _ => h.emptySet
  | _+1, t => h.opair (t 0) (tupleCode (Fin.tail t))

def tupleEntry : {d : ℕ} → Fin d → M → M
  | _+1, j => Fin.cases h.first (fun i x => tupleEntry i (h.second x)) j

@[simp] theorem tupleEntry_code {d : ℕ} (t : Fin d → M) (j : Fin d) :
    h.tupleEntry j (h.tupleCode t) = t j := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [tupleCode,tupleEntry]
    · simpa [tupleCode,tupleEntry] using ih (Fin.tail t) i

theorem classMap_tupleEntry {d : ℕ} (j : Fin d) : h.ClassMap (h.tupleEntry j) := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [tupleEntry] using h.classMap_first
    · simpa [tupleEntry] using h.classMap_second.comp h (ih i)

theorem classMap_tupleCode {d : ℕ} {t : Fin d → M → M} (ht : ∀ j, h.ClassMap (t j)) :
    h.ClassMap (fun x => h.tupleCode (fun j => t j x)) := by
  induction d with
  | zero => exact h.classMap_const _
  | succ d ih => exact (ht 0).pair h (ih (t := fun j => t j.succ) (fun j => ht j.succ))

def tupleSet : {d : ℕ} → (Fin d → M) → M
  | 0, _ => h.upair h.emptySet h.emptySet
  | _+1, S => h.product (S 0) (tupleSet (Fin.tail S))

theorem mem_tupleSet {d : ℕ} (S : Fin d → M) (x : M) :
    r x (h.tupleSet S) ↔ ∃ t : Fin d → M, (∀ j, r (t j) (S j)) ∧ x = h.tupleCode t := by
  induction d generalizing x with
  | zero =>
    simp only [tupleSet,h.mem_upair,or_self,tupleCode]
    exact ⟨fun e => ⟨Fin.elim0,fun j => j.elim0,e⟩,fun ⟨_,_,e⟩ => e⟩
  | succ d ih =>
    rw [tupleSet,h.mem_product]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (ih _ _).1 hb
      exact ⟨Fin.cons a t,fun j => Fin.cases ha ht j,by simp [tupleCode]⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,ht 0,_,(ih _ _).2 ⟨Fin.tail t,fun i => ht i.succ,rfl⟩,rfl⟩

theorem classMap_tupleSet {d : ℕ} {S : Fin d → M → M} (cs : ∀ j, h.ClassMap (S j)) :
    h.ClassMap (fun x => h.tupleSet (fun j => S j x)) := by
  induction d with
  | zero => exact h.classMap_const _
  | succ d ih => exact h.classMap_product (cs 0) (ih (S := fun j => S j.succ) (fun j => cs j.succ))

end
end Cotorsion.GBC.Model
