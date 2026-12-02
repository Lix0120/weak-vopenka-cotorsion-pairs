import WvpCpc.GBC.ClassFormula

namespace Cotorsion.GBC
universe u v
variable {M : Type u} {C : Type v} {k l n : ℕ}
open Elementary

namespace ClassTheory

inductive SetAxiom
  | extensional | empty | pairing | union | powerset | infinity | foundation

def SetAxiom.formula : SetAxiom → Elementary 0 0
  | .extensional => all (all ((all ((mem 0 2).iff (mem 0 1))).imp (eq 1 0)))
  | .empty => ex (all (mem 0 1).neg)
  | .pairing => all (all (ex (unordered 2 1 0)))
  | .union => all (ex (all ((mem 0 1).iff (ex ((mem 0 3).conj (mem 1 0))))))
  | .powerset => all (ex (all ((mem 0 1).iff (all ((mem 0 1).imp (mem 0 3))))))
  | .infinity => ex (ex ((all (mem 0 1).neg).conj ((mem 0 1).conj
      (all ((mem 0 2).imp (ex ((mem 0 3).conj (all ((mem 0 1).iff ((eq 0 2).disj (mem 0 2)))))))))))
  | .foundation => all ((ex (mem 0 1)).imp (ex ((mem 0 1).conj (all ((mem 0 1).imp (mem 0 2).neg)))))

def SetAxiom.Holds (r : M → M → Prop) : SetAxiom → Prop
  | .extensional => ∀ x y, (∀ z, r z x ↔ r z y) → x=y
  | .empty => ∃ e, ∀ z, ¬ r z e
  | .pairing => ∀ x y, ∃ p, PairSet r x y p
  | .union => ∀ x, ∃ s, ∀ y, r y s ↔ ∃ z, r z x ∧ r y z
  | .powerset => ∀ x, ∃ s, ∀ y, r y s ↔ ∀ z, r z y → r z x
  | .infinity => ∃ w e, (∀ z, ¬ r z e) ∧ r e w ∧
      ∀ x, r x w → ∃ y, r y w ∧ ∀ z, r z y ↔ z=x ∨ r z x
  | .foundation => ∀ x, (∃ y, r y x) → ∃ y, r y x ∧ ∀ z, r z y → ¬ r z x

theorem SetAxiom.realize (s : SetAxiom) (r : M → M → Prop) (K : Fin 0 → Set M) (x : Fin 0 → M) :
    s.formula.realize r K x ↔ s.Holds r := by
  cases s <;> simp [formula, Holds, Elementary.realize] <;> rfl

def separation : Elementary 1 0 :=
  all (ex (all ((mem 0 1).iff ((mem 0 2).conj (pred 0 0)))))

def replacement : Elementary 1 0 :=
  all ((all ((mem 0 1).imp (ex ((relation 0 1 0).conj
    (all ((relation 0 2 0).imp (eq 0 1))))))).imp
      (ex (all ((mem 0 1).iff (ex ((mem 0 3).conj (relation 0 0 1)))))))

def choice : Elementary 1 0 :=
  all ((ex (mem 0 1)).imp (ex ((mem 0 1).conj ((relation 0 1 0).conj
    (all ((relation 0 2 0).imp (eq 0 1)))))))

theorem realize_separation (r : M → M → Prop) (K : Fin 1 → Set M) (x : Fin 0 → M) :
    separation.realize r K x ↔ ∀ a, ∃ b, ∀ z, r z b ↔ r z a ∧ z ∈ K 0 := by
  simp [separation,Elementary.realize,Set.mem_def]
  rfl

theorem realize_replacement (r : M → M → Prop) (K : Fin 1 → Set M) (x : Fin 0 → M) :
    replacement.realize r K x ↔ ∀ a, (∀ z, r z a → ∃! y, Rel r (K 0) z y) →
      ∃ b, ∀ y, r y b ↔ ∃ z, r z a ∧ Rel r (K 0) z y := by
  simp [replacement,Elementary.realize,ExistsUnique]
  rfl

theorem realize_choice (r : M → M → Prop) (K : Fin 1 → Set M) (x : Fin 0 → M) :
    choice.realize r K x ↔ IsChoice r (K 0) := by
  simp [choice,Elementary.realize,IsChoice]
  rfl

def exClass (φ : ClassFormula (k+1) n) : ClassFormula k n :=
  (.allClass (φ.imp .falsum) : ClassFormula k n).imp .falsum

@[simp] theorem realize_exClass (r : M → M → Prop) (c : C → Set M) (φ : ClassFormula (k+1) n)
    (K : Fin k → C) (x : Fin n → M) :
    (exClass φ).realize r c K x ↔ ∃ A, φ.realize r c (Fin.cons A K) x := by
  simp [exClass,ClassFormula.realize]

private def renameClasses (σ : Fin k → Fin l) : {n : ℕ} → Elementary k n → Elementary l n
  | _, .falsum => .falsum
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .pred i j => .pred (σ i) j
  | _, .imp p q => (renameClasses σ p).imp (renameClasses σ q)
  | _, .all p => .all (renameClasses σ p)

private theorem realize_renameClasses (r : M → M → Prop) (σ : Fin k → Fin l) (K : Fin l → Set M)
    (φ : Elementary k n) (x : Fin n → M) : (renameClasses σ φ).realize r K x ↔ φ.realize r (K ∘ σ) x := by
  induction φ with
  | imp _ _ hp hq => exact imp_congr (hp x) (hq x)
  | all _ ih => exact forall_congr' (fun a => ih (Fin.cons a x))
  | _ => rfl

def comprehension (φ : Elementary k (n+1)) : ClassFormula k n :=
  exClass (all ((pred 0 0).iff (renameClasses Fin.succ φ))).toClassFormula

theorem realize_comprehension (r : M → M → Prop) (c : C → Set M) (φ : Elementary k (n+1))
    (K : Fin k → C) (x : Fin n → M) :
    (comprehension φ).realize r c K x ↔ φ.classOf r (c ∘ K) x ∈ Set.range c := by
  simp only [comprehension,realize_exClass,realize_toClassFormula,Elementary.realize,
    realize_iff,realize_renameClasses,Function.comp_apply,Fin.cons_zero]
  apply exists_congr
  intro A
  rw [Set.ext_iff]
  rfl

end ClassTheory
end Cotorsion.GBC
