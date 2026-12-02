import WvpCpc.Ineffable.Structures
import Mathlib.Tactic.FinCases

namespace Cotorsion.Ineffable
open CategoryTheory Set Classical
universe u
noncomputable section
variable {θ α β : O.{u}} {U : O.{u} → Set O.{u}} {P : Type*} [Preorder P]
abbrev Name (P : Type*) [Preorder P] (U : O.{u} → Set O.{u}) (θ β α : O.{u}) :=
  Generic.HomName P (structureAt U θ β) (structureAt U θ α)

namespace Name
variable (n : Name P U θ β α)

def holds (p : P) (x : Raw β) (y : Raw α) : Prop := n.Forces p (code x) (code y)
abbrev sets (p : P) (x : SetAt β) (y : SetAt α) := holds n p (.inl x) (.inl y)
abbrev lists (p : P) (x : ListAt β) (y : ListAt α) := holds n p (.inr x) (.inr y)

theorem mono {p q : P} {x y} (h : q ≤ p) (e : n.holds p x y) : n.holds q x y := n.forces_mono h e

theorem dense (p : P) (x : Raw β) : ∃ q ≤ p, ∃ y, n.holds q x y := by
  obtain ⟨q,hq,z,hz⟩ := n.forces_value p (code x)
  exact ⟨q,hq,code.symm z,by simpa [holds] using hz⟩

theorem determine {p : P} {x y} (h : ∀ q ≤ p, ∀ z, n.holds q x z → z = y) : n.holds p x y := by
  intro q hq z hz
  have hf : n.holds q x (code.symm z) := by simpa [holds] using n.forces_of_decides hz
  exact (code.apply_symm_apply z).symm.trans (congrArg code (h q hq _ hf))

theorem preserve (p : P) (s : Symbol θ) (x : Fin (arity s) → Raw β) (y : Fin (arity s) → Raw α)
    (hx : relation U β s x) (hd : ∀ i, n.holds p (x i) (y i)) : relation U α s y := by
  have comp {a : O.{u}} (f : Fin (arity s) → Raw a) : code.symm ∘ (code ∘ f) = f := by ext i; simp
  have hX : (structureAt U θ β).rel s (code ∘ x) := by change relation U β s _; rw [comp]; exact hx
  have hY := n.preserve_forces p s (code ∘ x) (code ∘ y) hX hd
  change relation U α s _ at hY
  rwa [comp] at hY

theorem sets_dense (p : P) (B : SetAt β) : ∃ q ≤ p, ∃ b, n.sets q B b := by
  obtain ⟨q,hq,y,hy⟩ := n.dense p (.inl B)
  obtain ⟨b,he⟩ := n.preserve q .setSort (fun _ => .inl B) (fun _ => y) ⟨B,rfl⟩ (fun _ => hy)
  change y = .inl b at he
  subst y
  exact ⟨q,hq,b,hy⟩

theorem lists_dense (p : P) (A : ListAt β) : ∃ q ≤ p, ∃ a, n.lists q A a := by
  obtain ⟨q,hq,y,hy⟩ := n.dense p (.inr A)
  obtain ⟨a,he⟩ := n.preserve q .listSort (fun _ => .inr A) (fun _ => y) ⟨A,rfl⟩ (fun _ => hy)
  change y = .inr a at he
  subst y
  exact ⟨q,hq,a,hy⟩

theorem constant (p : P) (c : Constant θ) : n.holds p (Ineffable.constant U β c) (Ineffable.constant U α c) := by
  apply n.determine
  intro q _ z hz
  exact n.preserve q (.const c) (fun _ => _) (fun _ => z) rfl (fun _ => hz)

theorem complement {p : P} {X x} (hx : n.sets p X x) : n.sets p (compl X) (compl x) := by
  apply n.determine
  intro q hq z hz
  exact n.preserve q .neg ![.inl X,.inl (compl X)] ![.inl x,z] rfl
    (fun i => by change Fin 2 at i; fin_cases i; exact n.mono hq hx; exact hz)

theorem intersect {p : P} {X Y x y} (hx : n.sets p X x) (hy : n.sets p Y y) :
    n.sets p (cap X Y) (cap x y) := by
  apply n.determine
  intro q hq z hz
  exact n.preserve q .intersection ![.inl X,.inl Y,.inl (cap X Y)] ![.inl x,.inl y,z] rfl
    (fun i => by change Fin 3 at i; fin_cases i; exact n.mono hq hx; exact n.mono hq hy; exact hz)

theorem agreement {p : P} {A a B b} (ha : n.lists p A a) (hb : n.sets p B b) :
    n.sets p (eqSet A B) (eqSet a b) := by
  apply n.determine
  intro q hq z hz
  exact n.preserve q .agreement ![.inr A,.inl B,.inl (eqSet A B)] ![.inr a,.inl b,z] rfl
    (fun i => by change Fin 3 at i; fin_cases i; exact n.mono hq ha; exact n.mono hq hb; exact hz)

theorem sets_unique {p X x y} (h : n.sets p X x) (h' : n.sets p X y) : x = y :=
  Sum.inl.inj (code.injective (n.forces_unique h h'))

end Name
end
end Cotorsion.Ineffable
