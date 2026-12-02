import WvpCpc.GBC.ClassChoice
import WvpCpc.Tower.SetTerms

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

def ValueOf (r : M → M → Prop) (f x y : M) : Prop := ∀ t, r t y ↔ ∃ b, GraphEntry r f x b ∧ r t b

namespace Elementary
variable {k n : ℕ}
def valueOf (f x y : Fin n) : Elementary k n := all ((mem 0 y.succ).iff (ex ((entry f.succ.succ x.succ.succ 0).conj (mem 1 0))))
@[simp] theorem realize_valueOf (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M) (f x y : Fin n) :
    (valueOf f x y).realize r K v ↔ ValueOf r (v f) (v x) (v y) := by simp [valueOf,ValueOf,realize]
end Elementary

namespace Model
variable (h : Model r classes)
include h in
theorem value_exists (f x : M) : ∃! y, ValueOf r f x y := by
  let φ := Elementary.entry (k:=0) (n:=3) 1 (Fin.succ (Fin.succ 0)) 0
  obtain ⟨s,hs⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) ![f,x] (h.unionSet (h.unionSet f))
  have hs' (y : M) : r y s ↔ GraphEntry r f x y := by
    have hb (hy : GraphEntry r f x y) : r y (h.unionSet (h.unionSet f)) := (h.mem_unionSet _ _).2
      ⟨h.upair x y,(h.mem_unionSet _ _).2 ⟨h.opair x y,h.graphEntry_iff.1 hy,h.mem_upair.2 (Or.inr rfl)⟩,h.mem_upair.2 (Or.inr rfl)⟩
    have e := hs y
    simp only [φ,Elementary.realize_entry,Fin.cons_zero,Fin.cons_one,Fin.cons_succ,Matrix.cons_val_zero,Matrix.cons_val_one] at e
    exact e.trans ⟨And.right,fun hy => ⟨hb hy,hy⟩⟩
  have hy (t : M) : r t (h.unionSet s) ↔ ∃ b, GraphEntry r f x b ∧ r t b := by simp only [h.mem_unionSet,hs']
  exact ⟨_,hy,fun v hv => h.extensional _ _ (fun t => (hv t).trans (hy t).symm)⟩

noncomputable def value (f x : M) := (h.value_exists f x).choose

theorem valueOf_iff {f x y : M} : ValueOf r f x y ↔ y = h.value f x :=
  ⟨(h.value_exists f x).choose_spec.2 _,fun e => e ▸ (h.value_exists f x).choose_spec.1⟩

end Model

namespace SetTerm
variable (h : Model r classes) {A B : Type}
noncomputable def interpret : Expr A → (A → M) → M
  | .var i,v => v i
  | .pair a b,v => h.opair (interpret a v) (interpret b v)
  | .app a b,v => h.value (interpret a v) (interpret b v)

def subst (f : A → Expr B) : Expr A → Expr B
  | .var i => f i
  | .pair a b => .pair (subst f a) (subst f b)
  | .app a b => .app (subst f a) (subst f b)

theorem interpret_subst (f : A → Expr B) (t : Expr A) (v : B → M) :
    interpret h (subst f t) v = interpret h t (fun i => interpret h (f i) v) := by
  induction t with
  | var => rfl
  | pair _ _ ih jh => simp only [subst,interpret,ih,jh]
  | app _ _ ih jh => simp only [subst,interpret,ih,jh]

variable {k n : ℕ}
private def wrap (e : Elementary k (n+2)) (f g : Elementary k (n+2)) : Elementary k n := Elementary.ex (Elementary.ex (f.conj (g.conj e)))

def formula {A : Type} {k : ℕ} : (t : Expr A) → {n : ℕ} → (A → Fin n) → Fin n → Elementary k n
  | .var i,_,ρ,z => .eq z (ρ i)
  | .pair a b,_,ρ,z => wrap (Elementary.ordered 1 0 z.succ.succ)
      (formula a (Fin.succ ∘ Fin.succ ∘ ρ) 1) (formula b (Fin.succ ∘ Fin.succ ∘ ρ) 0)
  | .app a b,_,ρ,z => wrap (Elementary.valueOf 1 0 z.succ.succ)
      (formula a (Fin.succ ∘ Fin.succ ∘ ρ) 1) (formula b (Fin.succ ∘ Fin.succ ∘ ρ) 0)

theorem realize_formula (K : Fin k → Set M) (t : Expr A) (ρ : A → Fin n) (z : Fin n) (v : Fin n → M) :
    (formula t ρ z).realize r K v ↔ v z = interpret h t (v ∘ ρ) := by
  induction t generalizing n with
  | var => rfl
  | pair a b ih jh =>
    simp only [formula,wrap,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,ih,jh,h.ordered_iff]
    change (∃ x y,x = interpret h a (v ∘ ρ) ∧ y = interpret h b (v ∘ ρ) ∧ v z = h.opair x y) ↔ _
    simp [interpret]
  | app a b ih jh =>
    simp only [formula,wrap,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_valueOf,ih,jh,h.valueOf_iff]
    change (∃ x y,x = interpret h a (v ∘ ρ) ∧ y = interpret h b (v ∘ ρ) ∧ v z = h.value x y) ↔ _
    simp [interpret]

end SetTerm

theorem opair_material {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) (x y : ZFSet.{u}) :
    h.opair x y = ZFSet.pair x y := (orderedPair_material _ _ _).1 (h.is_opair x y)

theorem value_material {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) (f x : ZFSet.{u}) :
    h.value f x = app f x := Eq.symm (h.valueOf_iff.1 fun t => by
      simpa [GraphEntry,orderedPair_material] using (mem_app (g:=f) (x:=x) (z:=t)))

theorem interpret_material {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) {A : Type} (t : Expr A) (v : A → ZFSet.{u}) :
    SetTerm.interpret h t v = t.eval v := by
  induction t with
  | var => rfl
  | pair _ _ ih jh => simp [SetTerm.interpret,Expr.eval,opair_material,ih,jh]
  | app _ _ ih jh => simp [SetTerm.interpret,Expr.eval,value_material,ih,jh]

end Cotorsion.GBC
