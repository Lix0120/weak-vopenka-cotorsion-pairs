import WvpCpc.Reflection.Relational
import Mathlib.Order.Directed
import Mathlib.Data.Finset.Image

namespace Cotorsion
open CategoryTheory Function Set
universe u v w
noncomputable section
namespace Generic
variable {S : Type v} {arity : S → ℕ}

/-- A forcing name for a homomorphism of two ground structures, given by the conditions
deciding a ground value at each ground point. -/
structure HomName (P : Type w) [Preorder P] (X Y : RelStructure.{u} arity) where
  decides : P → X.Carrier → Y.Carrier → Prop
  mono : ∀ {p q x y}, q ≤ p → decides p x y → decides q x y
  exists_value : ∀ p x, ∃ q ≤ p, ∃ y, decides q x y
  functional : ∀ {p x y z}, decides p x y → decides p x z → y = z
  preserve : ∀ {p} s (x : Fin (arity s) → X.Carrier) (y : Fin (arity s) → Y.Carrier),
    X.rel s x → (∀ i, decides p (x i) (y i)) → Y.rel s y

namespace HomName
variable {P : Type w} [Preorder P] {X Y : RelStructure.{u} arity} (n : HomName P X Y)

def check (f : X ⟶ Y) : HomName P X Y where
  decides _ x y := f.toFun x = y
  mono _ := id
  exists_value p x := ⟨p,le_rfl,f.toFun x,rfl⟩
  functional h h' := h.symm.trans h'
  preserve s x y h e := (funext e : f.toFun ∘ x = y) ▸ f.preserve s x h

def below (p : P) : HomName (Iic p) X Y where
  decides q := n.decides q.val
  mono := fun h e => n.mono h e
  exists_value q x := by
    obtain ⟨r,hr,y,hy⟩ := n.exists_value q.val x
    exact ⟨⟨r,hr.trans q.prop⟩,hr,y,hy⟩
  functional := fun h h' => n.functional h h'
  preserve := fun s x y h e => n.preserve s x y h e

/-- A filter meeting the decision sets interprets the name as a homomorphism. -/
theorem interpretation (G : Set P) (ne : G.Nonempty) (dir : DirectedOn (· ≥ ·) G)
    (meet : ∀ x, ∃ p ∈ G, ∃ y, n.decides p x y) :
    ∃ f : X ⟶ Y, ∀ x y, f.toFun x = y ↔ ∃ p ∈ G, n.decides p x y := by
  classical
  choose p hp f hf using meet
  have lower {α : Type} (a : Finset α) (q : α → P) (h : ∀ i ∈ a, q i ∈ G) :
      ∃ r ∈ G, ∀ i ∈ a, r ≤ q i := by
    induction a using Finset.induction_on with
    | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
    | @insert b a hb ih =>
      obtain ⟨r,hr,hle⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      obtain ⟨t,ht,htr,htb⟩ := dir _ hr _ (h b (Finset.mem_insert_self ..))
      exact ⟨t,ht,fun x hx => (Finset.mem_insert.mp hx).elim (fun he => he ▸ htb) (fun ha => htr.trans (hle x ha))⟩
  refine ⟨⟨f,fun s x hx => ?_⟩,fun x y => ?_⟩
  · obtain ⟨q,_,hq⟩ := lower (Finset.univ : Finset (Fin (arity s))) (fun a => p (x a)) (fun i _ => hp (x i))
    exact n.preserve s x (f ∘ x) hx (fun i => n.mono (hq i (Finset.mem_univ _)) (hf _))
  · constructor
    · rintro rfl
      exact ⟨p x,hp x,hf x⟩
    · rintro ⟨q,hq,hv⟩
      obtain ⟨r,_,h₁,h₂⟩ := dir _ (hp x) _ hq
      exact n.functional (n.mono h₁ (hf x)) (n.mono h₂ hv)

end HomName

/-- A counterexample to generic weak Vopěnka's principle in a fixed relational language. -/
structure Counterexample {S : Type u} (arity : S → ℕ) where
  obj : Ordinal.{u} → RelStructure.{u} arity
  hom : ∀ {i j : Ordinal.{u}}, i ≤ j → (obj j ⟶ obj i)
  le_of_name : ∀ {i j} {P : Type u} [Preorder P] [Nonempty P], HomName P (obj j) (obj i) → i ≤ j
  agree : ∀ {i j} (h : i ≤ j) {P : Type u} [Preorder P] (n : HomName P (obj j) (obj i)) {p x y},
    n.decides p x y → y = (hom h).toFun x

end Generic

def GenericWeakVopenka : Prop := ∀ {S : Type u} (arity : S → ℕ), IsEmpty (Generic.Counterexample arity)

end
end Cotorsion
