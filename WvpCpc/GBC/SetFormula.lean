import WvpCpc.GBC.SetTerms

namespace Cotorsion.GBC
open InverseSystem.Material
universe u

/-- Elementary formulas with named set variables, pairing and evaluation. -/
inductive SetFormula (k : ℕ) where
  | eq (a b : Expr ℕ)
  | mem (a b : Expr ℕ)
  | pred (F : Fin k) (a : Expr ℕ)
  | falsum
  | conj (p q : SetFormula k)
  | disj (p q : SetFormula k)
  | imp (p q : SetFormula k)
  | iff (p q : SetFormula k)
  | all (i : ℕ) (p : SetFormula k)
  | ex (i : ℕ) (p : SetFormula k)
  | apply (p : SetFormula k) (args : ℕ → Expr ℕ)

namespace SetFormula
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes) {k : ℕ} (K : Fin k → Set M)

def interpret : SetFormula k → (ℕ → M) → Prop
  | .eq a b,v => SetTerm.interpret h a v = SetTerm.interpret h b v
  | .mem a b,v => r (SetTerm.interpret h a v) (SetTerm.interpret h b v)
  | .pred F a,v => SetTerm.interpret h a v ∈ K F
  | .falsum,_ => False
  | .conj p q,v => interpret p v ∧ interpret q v
  | .disj p q,v => interpret p v ∨ interpret q v
  | .imp p q,v => interpret p v → interpret q v
  | .iff p q,v => interpret p v ↔ interpret q v
  | .all i p,v => ∀ x, interpret p (Function.update v i x)
  | .ex i p,v => ∃ x, interpret p (Function.update v i x)
  | .apply p args,v => interpret p (fun i => SetTerm.interpret h (args i) v)

private def atom₂ {n : ℕ} (a b : Expr (Fin n)) (f : Fin (n+2) → Fin (n+2) → Elementary k (n+2)) : Elementary k n :=
  Elementary.ex (Elementary.ex ((SetTerm.formula a (Fin.succ ∘ Fin.succ) 1).conj
    ((SetTerm.formula b (Fin.succ ∘ Fin.succ) 0).conj (f 1 0))))

private def underBinder {n : ℕ} (σ : ℕ → Expr (Fin n)) (i : ℕ) : ℕ → Expr (Fin (n+1)) :=
  Function.update (fun j => SetTerm.subst (fun x => Expr.var x.succ) (σ j)) i (.var 0)

def compile : SetFormula k → ∀ {n : ℕ}, (ℕ → Expr (Fin n)) → Elementary k n
  | .eq a b,_,σ => atom₂ (SetTerm.subst σ a) (SetTerm.subst σ b) Elementary.eq
  | .mem a b,_,σ => atom₂ (SetTerm.subst σ a) (SetTerm.subst σ b) Elementary.mem
  | .pred F a,_,σ => Elementary.ex ((SetTerm.formula (SetTerm.subst σ a) Fin.succ 0).conj (.pred F 0))
  | .falsum,_,_ => .falsum
  | .conj p q,_,σ => (compile p σ).conj (compile q σ)
  | .disj p q,_,σ => (compile p σ).disj (compile q σ)
  | .imp p q,_,σ => (compile p σ).imp (compile q σ)
  | .iff p q,_,σ => (compile p σ).iff (compile q σ)
  | .all i p,_,σ => .all (compile p (underBinder σ i))
  | .ex i p,_,σ => .ex (compile p (underBinder σ i))
  | .apply p args,_,σ => compile p (fun i => SetTerm.subst σ (args i))

private theorem env_underBinder {n : ℕ} (σ : ℕ → Expr (Fin n)) (i : ℕ) (v : Fin n → M) (x : M) :
    (fun j => SetTerm.interpret h (underBinder σ i j) (Fin.cons x v)) = Function.update (fun j => SetTerm.interpret h (σ j) v) i x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [underBinder,SetTerm.interpret]
  · simp [underBinder,Function.update_of_ne e,SetTerm.interpret_subst,SetTerm.interpret]

private theorem realize_atom₂ {n : ℕ} (v : Fin n → M) (a b : Expr (Fin n)) (f : Fin (n+2) → Fin (n+2) → Elementary k (n+2))
    (R : M → M → Prop) (hf : ∀ x y, (f 1 0).realize r K (Fin.cons y (Fin.cons x v)) ↔ R x y) :
    (atom₂ a b f).realize r K v ↔ R (SetTerm.interpret h a v) (SetTerm.interpret h b v) := by
  simp only [atom₂,Elementary.realize_ex,Elementary.realize_conj,SetTerm.realize_formula h,hf]
  change (∃ x y, x = SetTerm.interpret h a v ∧ y = SetTerm.interpret h b v ∧ R x y) ↔ _
  simp

/-- Realization of a formula with set terms is equivalent to realization of its elementary formula. -/
theorem realize_compile (p : SetFormula k) {n : ℕ} (σ : ℕ → Expr (Fin n)) (v : Fin n → M) :
    (p.compile σ).realize r K v ↔ p.interpret h K (fun j => SetTerm.interpret h (σ j) v) := by
  induction p generalizing n with
  | eq a b => exact (realize_atom₂ h K v _ _ _ (· = ·) (fun _ _ => Iff.rfl)).trans (by simp [interpret,SetTerm.interpret_subst])
  | mem a b => exact (realize_atom₂ h K v _ _ _ r (fun _ _ => Iff.rfl)).trans (by simp [interpret,SetTerm.interpret_subst])
  | pred F a =>
    simp only [compile,Elementary.realize_ex,Elementary.realize_conj,SetTerm.realize_formula h,Elementary.realize,Fin.cons_zero]
    change (∃ x,x = SetTerm.interpret h (SetTerm.subst σ a) v ∧ x ∈ K F) ↔ _
    simp [interpret,SetTerm.interpret_subst]
  | falsum => rfl
  | conj p q hp hq => simp only [compile,interpret,Elementary.realize_conj,hp,hq]
  | disj p q hp hq => simp only [compile,interpret,Elementary.realize_disj,hp,hq]
  | imp p q hp hq => simp only [compile,interpret,Elementary.realize,hp,hq]
  | iff p q hp hq => simp only [compile,interpret,Elementary.realize_iff,hp,hq]
  | all i p hp => simp only [compile,interpret,Elementary.realize,hp,env_underBinder]
  | ex i p hp => simp only [compile,interpret,Elementary.realize_ex,hp,env_underBinder]
  | apply p args hp => simp only [compile,interpret,hp,SetTerm.interpret_subst]

def call (p : SetFormula k) (args : List (Expr ℕ)) := p.apply fun i => args[i]?.getD (.var 0)

def allIn (i : ℕ) (v : Expr ℕ) (p : SetFormula k) := all i ((mem (.var i) v).imp p)
def exIn (i : ℕ) (v : Expr ℕ) (p : SetFormula k) := ex i ((mem (.var i) v).conj p)

theorem comprehension (p : SetFormula k) {n : ℕ} (σ : ℕ → Expr (Fin (n+1))) (v : Fin n → M) (hK : ∀ i,K i ∈ classes) :
    {x | p.interpret h K (fun i => SetTerm.interpret h (σ i) (Fin.cons x v))} ∈ classes := by
  have e : (p.compile σ).classOf r K v = {x | p.interpret h K (fun i => SetTerm.interpret h (σ i) (Fin.cons x v))} :=
    Set.ext (fun x => realize_compile h K p σ (Fin.cons x v))
  exact e ▸ h.comprehension (p.compile σ) K hK v

/-- Realization in the material set universe. -/
def holds (K : Fin k → Set ZFSet.{u}) : SetFormula k → (ℕ → ZFSet.{u}) → Prop
  | .eq a b,v => a.eval v = b.eval v
  | .mem a b,v => a.eval v ∈ b.eval v
  | .pred F a,v => a.eval v ∈ K F
  | .falsum,_ => False
  | .conj p q,v => holds K p v ∧ holds K q v
  | .disj p q,v => holds K p v ∨ holds K q v
  | .imp p q,v => holds K p v → holds K q v
  | .iff p q,v => holds K p v ↔ holds K q v
  | .all i p,v => ∀ x, holds K p (Function.update v i x)
  | .ex i p,v => ∃ x, holds K p (Function.update v i x)
  | .apply p args,v => holds K p (fun i => (args i).eval v)

theorem interpret_material_iff {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes)
    (K : Fin k → Set ZFSet.{u}) (p : SetFormula k) (v : ℕ → ZFSet.{u}) : p.interpret h K v ↔ holds K p v := by
  induction p generalizing v <;> simp_all only [interpret,holds,interpret_material,MaterialMem]

end SetFormula
end Cotorsion.GBC
