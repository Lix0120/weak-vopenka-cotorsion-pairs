import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace Cotorsion.GBC
universe u v
variable {M : Type u}

/-- An elementary formula of class theory. Only set variables are bound. -/
inductive Elementary (k : ℕ) : ℕ → Type
  | falsum {n} : Elementary k n
  | eq {n} (i j : Fin n) : Elementary k n
  | mem {n} (i j : Fin n) : Elementary k n
  | pred {n} (A : Fin k) (i : Fin n) : Elementary k n
  | imp {n} (p q : Elementary k n) : Elementary k n
  | all {n} (p : Elementary k (n+1)) : Elementary k n

def Elementary.realize (r : M → M → Prop) {k : ℕ} (K : Fin k → Set M) :
    {n : ℕ} → Elementary k n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => r (v i) (v j)
  | _, .pred A i, v => K A (v i)
  | _, .imp p q, v => p.realize r K v → q.realize r K v
  | _, .all p, v => ∀ x, p.realize r K (Fin.cons x v)

def Elementary.classOf {k n : ℕ} (p : Elementary k (n+1)) (r : M → M → Prop)
    (K : Fin k → Set M) (v : Fin n → M) : Set M := {x | p.realize r K (Fin.cons x v)}

def PairSet (r : M → M → Prop) (x y t : M) : Prop := ∀ a, r a t ↔ a = x ∨ a = y

def OrderedPair (r : M → M → Prop) (x y z : M) : Prop :=
  ∃ s t, PairSet r x x s ∧ PairSet r x y t ∧ PairSet r s t z

def Rel (r : M → M → Prop) (G : Set M) (x y : M) : Prop := ∃ z ∈ G, OrderedPair r x y z

def TransitiveSet (r : M → M → Prop) (x : M) : Prop := ∀ y, r y x → ∀ z, r z y → r z x

def OrdinalIn (r : M → M → Prop) (x : M) : Prop :=
  TransitiveSet r x ∧ ∀ y, r y x → TransitiveSet r y

def GraphEntry (r : M → M → Prop) (f x y : M) : Prop := ∃ p, r p f ∧ OrderedPair r x y p

def IsChoice (r : M → M → Prop) (G : Set M) : Prop :=
  ∀ x, (∃ a, r a x) → ∃ y, r y x ∧ Rel r G x y ∧ ∀ z, Rel r G x z → z = y

/-- The set and class axioms of Gödel–Bernays set theory with global choice.
Class extensionality is extensionality of subsets of M. -/
structure Model (r : M → M → Prop) (classes : Set (Set M)) : Prop where
  extensional : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  empty : ∃ e, ∀ x, ¬ r x e
  pairing : ∀ x y, ∃ p, PairSet r x y p
  union : ∀ x, ∃ s, ∀ y, r y s ↔ ∃ z, r z x ∧ r y z
  powerset : ∀ x, ∃ s, ∀ y, r y s ↔ ∀ z, r z y → r z x
  infinity : ∃ w e, (∀ z, ¬ r z e) ∧ r e w ∧ ∀ x, r x w →
    ∃ y, r y w ∧ ∀ z, r z y ↔ z = x ∨ r z x
  foundation : ∀ x, (∃ y, r y x) → ∃ y, r y x ∧ ∀ z, r z y → ¬ r z x
  comprehension : ∀ {k n} (p : Elementary k (n+1)) (K : Fin k → Set M),
    (∀ i, K i ∈ classes) → ∀ v : Fin n → M, p.classOf r K v ∈ classes
  separation : ∀ A ∈ classes, ∀ x, ∃ y, ∀ z, r z y ↔ r z x ∧ z ∈ A
  replacement : ∀ G ∈ classes, ∀ x, (∀ z, r z x → ∃! y, Rel r G z y) →
    ∃ s, ∀ y, r y s ↔ ∃ z, r z x ∧ Rel r G z y
  globalChoice : ∃ G ∈ classes, IsChoice r G

/-- The least collection of classes closed under elementary comprehension and containing A. -/
inductive Generated (r : M → M → Prop) (A : Set (Set M)) : Set M → Prop
  | param {C : Set M} (h : C ∈ A) : Generated r A C
  | comprehension {k n} (p : Elementary k (n+1)) (K : Fin k → Set M)
      (hK : ∀ i, Generated r A (K i)) (v : Fin n → M) : Generated r A (p.classOf r K v)

theorem generated_le {r : M → M → Prop} {A D : Set (Set M)} (h : A ⊆ D)
    (closed : ∀ {k n} (p : Elementary k (n+1)) (K : Fin k → Set M),
      (∀ i, K i ∈ D) → ∀ v : Fin n → M, p.classOf r K v ∈ D) : ∀ X, Generated r A X → X ∈ D := by
  intro X hx
  induction hx with
  | param hX => exact h hX
  | comprehension p K _ v ih => exact closed p K ih v

end Cotorsion.GBC
