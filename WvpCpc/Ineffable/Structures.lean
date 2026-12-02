import WvpCpc.Ineffable.Lists
import WvpCpc.Ineffable.Forces

namespace Cotorsion.Ineffable
open CategoryTheory Set Ordinal Classical
universe u
noncomputable section

inductive Constant (θ : O.{u}) : Type u
  | empty | ineffables | givenList | zeroList | atom (ξ : indices θ)
inductive Symbol (θ : O.{u}) : Type u
  | setSort | listSort | const (c : Constant θ) | neg | intersection | agreement

abbrev arity {θ : O.{u}} : Symbol θ → ℕ
  | .setSort | .listSort | .const _ => 1
  | .neg => 2
  | .intersection | .agreement => 3

variable {θ : O.{u}} (U : O.{u} → Set O.{u})
def constant (α : O.{u}) : Constant θ → Raw α
  | .empty => .inl ⟨∅,empty_subset _⟩
  | .ineffables => .inl (cut α I)
  | .givenList => .inr (atList α U)
  | .zeroList => .inr (emptyList α)
  | .atom ξ => .inl (cut α {(index ξ).val})

def asSet {α : O.{u}} : Raw α → SetAt α
  | .inl s => s
  | .inr _ => ⟨∅,empty_subset _⟩
def asList {α : O.{u}} : Raw α → ListAt α
  | .inr A => A
  | .inl _ => emptyList α

def relation (α : O.{u}) : (s : Symbol θ) → (Fin (arity s) → Raw α) → Prop
  | .setSort,t => ∃ B, t 0 = .inl B
  | .listSort,t => ∃ A, t 0 = .inr A
  | .const c,t => t 0 = constant U α c
  | .neg,t => t 1 = .inl (compl (asSet (t 0)))
  | .intersection,t => t 2 = .inl (cap (asSet (t 0)) (asSet (t 1)))
  | .agreement,t => t 2 = .inl (eqSet (asList (t 0)) (asSet (t 1)))

def structureAt (θ α : O.{u}) : RelStructure.{u} (@arity θ) where
  Carrier := Code α
  rel s t := relation U α s (code.symm ∘ t)

theorem down_constant {α β : O.{u}} (h : α ≤ β) (c : Constant θ) :
    down α (constant U β c) = constant U α c := by
  have hs (s : Set O.{u}) : downSet α (cut β s) = cut α s := by
    apply Subtype.ext
    ext ξ
    change (ξ ∈ s ∧ ξ ≤ β) ∧ ξ ≤ α ↔ ξ ∈ s ∧ ξ ≤ α
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hv => ⟨⟨hv.1,hv.2.trans h⟩,hv.2⟩⟩
  cases c with
  | empty => exact congrArg Sum.inl (Subtype.ext (Set.empty_inter _))
  | ineffables => exact congrArg Sum.inl (hs I)
  | atom ξ => exact congrArg Sum.inl (hs _)
  | givenList =>
    apply congrArg Sum.inr
    apply ListAt.ext
    intro ξ
    by_cases hξ : ξ ≤ α
    · simp [downList,atList,hξ,hξ.trans h]
    · simp [downList,atList,hξ]
  | zeroList => apply congrArg Sum.inr; apply ListAt.ext; intro ξ; simp [downList,atList,emptyList]

@[simp] theorem down_inl {α β : O.{u}} (x : SetAt β) : down α (.inl x) = .inl (downSet α x) := rfl

theorem down_asSet {α β : O.{u}} (x : Raw β) : asSet (down α x) = downSet α (asSet x) := by
  cases x with
  | inl s => rfl
  | inr A => exact Subtype.ext (Set.empty_inter _).symm

theorem down_asList {α β : O.{u}} (x : Raw β) : asList (down α x) = downList α (asList x) := by
  cases x with
  | inr A => rfl
  | inl s => apply ListAt.ext; intro ξ; simp [down,asList,downList,atList,emptyList]

theorem down_compl {α β : O.{u}} (h : α ≤ β) (s : SetAt β) : downSet α (compl s) = compl (downSet α s) := by
  apply Subtype.ext
  ext ξ
  change (ξ ≤ β ∧ ξ ∉ s.val) ∧ ξ ≤ α ↔ ξ ≤ α ∧ ¬ (ξ ∈ s.val ∧ ξ ≤ α)
  constructor
  · exact fun q => ⟨q.2,fun e => q.1.2 e.1⟩
  · exact fun q => ⟨⟨q.1.trans h,fun e => q.2 ⟨e,q.1⟩⟩,q.1⟩

theorem down_cap {α β : O.{u}} (s t : SetAt β) : downSet α (cap s t) = cap (downSet α s) (downSet α t) := by
  apply Subtype.ext
  ext ξ
  change (ξ ∈ s.val ∧ ξ ∈ t.val) ∧ ξ ≤ α ↔ (ξ ∈ s.val ∧ ξ ≤ α) ∧ ξ ∈ t.val ∧ ξ ≤ α
  tauto

def restriction {α β : O.{u}} (h : α ≤ β) : structureAt U θ β ⟶ structureAt U θ α where
  toFun x := code (down α (code.symm x))
  preserve s t ht := by
    change relation U α s _ 
    change relation U β s _ at ht
    cases s with
    | setSort =>
      obtain ⟨s,hs⟩ := ht
      exact ⟨downSet α s,by simpa [Function.comp_def,hs] using congrArg (down α) hs⟩
    | listSort =>
      obtain ⟨A,hA⟩ := ht
      exact ⟨downList α A,by simpa [Function.comp_def,hA] using congrArg (down α) hA⟩
    | const c =>
      simpa [relation,Function.comp_def,down_constant U h c] using (congrArg (down α) ht).trans (down_constant U h c)
    | neg =>
      simpa [relation,Function.comp_def,down_asSet,down_compl h] using congrArg (down α) ht
    | intersection =>
      simpa [relation,Function.comp_def,down_asSet,down_cap] using congrArg (down α) ht
    | agreement =>
      simpa [relation,Function.comp_def,down_asSet,down_asList,down_eqSet h] using congrArg (down α) ht

end
end Cotorsion.Ineffable
