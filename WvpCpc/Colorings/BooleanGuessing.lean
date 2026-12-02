import WvpCpc.Colorings.BooleanCover
import WvpCpc.Colorings.ISP

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u v
variable {D : Type u} {B : Type v} [CompleteBooleanAlgebra B]

theorem eqAt_inf {p : B} {s t : D → B} (h : EqAt p s t) (x : D) : p ⊓ s x = p ⊓ t x :=
  le_antisymm (le_inf inf_le_left (h.1 x)) (le_inf inf_le_left (h.2 x))

theorem eqAt_of_inf {p : B} {s t : D → B} (h : ∀ x, p ⊓ s x = p ⊓ t x) : EqAt p s t :=
  ⟨fun x => (h x).le.trans inf_le_right,fun x => (h x).ge.trans inf_le_right⟩

theorem eqAt_mono {p q : B} {s t : D → B} (hp : q ≤ p) (h : EqAt p s t) : EqAt q s t :=
  ⟨subset_mono hp h.1,subset_mono hp h.2⟩

theorem eqAt_refl (p : B) (s : D → B) : EqAt p s s := ⟨subset_refl _ _,subset_refl _ _⟩

theorem eqAt_trans {p : B} {s t u : D → B} (h : EqAt p s t) (k : EqAt p t u) : EqAt p s u :=
  ⟨subset_trans h.1 k.1,subset_trans k.2 h.2⟩

/-- A local relation with one subset and one point as parameters. The witnesses
are two points and a subset. Local equality of names preserves the relation. -/
structure Relation (B : Type v) (D : Type u) [CompleteBooleanAlgebra B] where
  holds : B → (D → B) → D → D → D → (D → B) → Prop
  mono : ∀ {p q a e x y h}, q ≤ p → holds p a e x y h → holds q a e x y h
  congr : ∀ {p a a' e x y h h'}, EqAt p a a' → EqAt p h h' → holds p a e x y h → holds p a' e x y h'

/-- In the two-sorted structure with sorts D and its powerset, E and M denote
the points and subsets in the model. Elementarity is the Tarski--Vaught criterion. -/
structure GuessingAt {I : Type} (Q : I → Relation B D) (p : B) (d : D) where
  E : D → B
  M : (D → B) → B
  param : p ≤ E d
  extensional : ∀ {q a a'}, q ≤ p → EqAt q a a' → q ≤ M a → q ≤ M a'
  countable_subset : ∀ {q a}, q ≤ p → q ≤ M a → CountableAt q a → SubsetAt q a E
  internal : ∀ {q a}, q ≤ p → q ≠ ⊥ → SubsetAt q a E → CountableAt q a →
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ t, r ≤ M t ∧ CountableAt r t ∧ SubsetAt r a t
  guess : ∀ {q a}, q ≤ p → q ≠ ⊥ → SubsetAt q a E →
    (∀ r ≤ q, r ≠ ⊥ → ∀ t, r ≤ M t → CountableAt r t →
      ∃ s ≤ r, s ≠ ⊥ ∧ s ≤ M (fun x => a x ⊓ t x)) →
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ h, r ≤ M h ∧ EqAt r (fun x => h x ⊓ E x) a
  elementary : ∀ i {q a e x y h}, q ≤ p → q ≠ ⊥ → q ≤ M a → q ≤ E e → (Q i).holds q a e x y h →
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ x' y' h', r ≤ E x' ∧ r ≤ E y' ∧ r ≤ M h' ∧ (Q i).holds r a e x' y' h'

/-- Boolean-valued reflection to a guessing, internally unbounded model of size
less than μ, restricted to the two ground sorts D and the names for subsets of D. -/
def ReflectsGuessing (b : B) (μ : Ordinal.{u}) :=
  ∀ (D : Type u) (d : D) (I : Type) [Countable I] (Q : I → Relation B D),
    ∀ t ≤ b, t ≠ ⊥ → ∃ p ≤ t, p ≠ ⊥ ∧ ∃ (N : GuessingAt Q p d) (α : Ordinal.{u}), α < μ ∧
      ∃ f : α.toType → Element B D, ∀ x, p ⊓ N.E x ≤ ⨆ i, (f i).val x

end Cotorsion.Colorings.BooleanNames
