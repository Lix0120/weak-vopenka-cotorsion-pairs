import WvpCpc.GBC.Elementary
import Mathlib.Tactic.DeriveCountable

namespace Cotorsion.GBC

/-- Formulas with set and class quantifiers. Index zero is the innermost bound variable. -/
inductive ClassFormula : ℕ → ℕ → Type
  | falsum {k n} : ClassFormula k n
  | eq {k n} (i j : Fin n) : ClassFormula k n
  | mem {k n} (i j : Fin n) : ClassFormula k n
  | pred {k n} (c : Fin k) (i : Fin n) : ClassFormula k n
  | imp {k n} (p q : ClassFormula k n) : ClassFormula k n
  | allSet {k n} (p : ClassFormula k (n+1)) : ClassFormula k n
  | allClass {k n} (p : ClassFormula (k+1) n) : ClassFormula k n
  deriving Countable

universe u v
variable {M : Type u} {C : Type v} {k n : ℕ}

def ClassFormula.realize (r : M → M → Prop) (c : C → Set M) :
    {k n : ℕ} → ClassFormula k n → (Fin k → C) → (Fin n → M) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .eq i j, _, x => x i = x j
  | _, _, .mem i j, _, x => r (x i) (x j)
  | _, _, .pred i j, K, x => x j ∈ c (K i)
  | _, _, .imp p q, K, x => p.realize r c K x → q.realize r c K x
  | _, _, .allSet p, K, x => ∀ a, p.realize r c K (Fin.cons a x)
  | _, _, .allClass p, K, x => ∀ A, p.realize r c (Fin.cons A K) x

def Elementary.toClassFormula : {n : ℕ} → Elementary k n → ClassFormula k n
  | _, .falsum => .falsum
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .pred i j => .pred i j
  | _, .imp p q => p.toClassFormula.imp q.toClassFormula
  | _, .all p => p.toClassFormula.allSet

@[simp] theorem Elementary.realize_toClassFormula (r : M → M → Prop) (c : C → Set M)
    (φ : Elementary k n) (K : Fin k → C) (x : Fin n → M) :
    φ.toClassFormula.realize r c K x ↔ φ.realize r (c ∘ K) x := by
  induction φ with
  | imp _ _ hp hq => exact imp_congr (hp x) (hq x)
  | all _ ih => exact forall_congr' (fun a => ih (Fin.cons a x))
  | _ => rfl

end Cotorsion.GBC
