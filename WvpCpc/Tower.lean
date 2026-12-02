import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Ordinal.Basic

/-! Right `R`-modules are left `Rᵐᵒᵖ`-modules. -/

namespace Cotorsion

open Order

universe u v w i

/-- An inverse system of modules on a preorder. -/
structure InverseSystem (S : Type w) [Ring S] {I : Type i} [Preorder I]
    (A : I → Type v) [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] where
  map : ∀ {α β : I}, α ≤ β → A β →ₗ[S] A α
  map_self : ∀ α, map (le_refl α) = LinearMap.id
  map_comp : ∀ {α β γ : I} (h : α ≤ β) (k : β ≤ γ),
    (map h).comp (map k) = map (h.trans k)

namespace InverseSystem

section Limit

variable {S : Type w} [Ring S] {I : Type i} [Preorder I]
  {A : I → Type v} [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)]
  (a : InverseSystem S A)

/-- The inverse limit over the stages strictly below `λ`. -/
def limit (lam : I) : Submodule S ((α : Set.Iio lam) → A α.1) where
  carrier := {x | ∀ (α β : Set.Iio lam) (h : α.1 ≤ β.1), a.map h (x β) = x α}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy α β h => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx α β h) (hy α β h))
  smul_mem' := fun r _ hx α β h => (map_smul _ _ _).trans (congrArg (r • ·) (hx α β h))

/-- Evaluation at a stage below the limit. -/
def limitProj {lam : I} (α : Set.Iio lam) : a.limit lam →ₗ[S] A α.1 where
  toFun x := x.1 α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The universal property of the module of compatible families. -/
theorem existsUnique_limitLift {lam : I} {M : Type*} [AddCommGroup M] [Module S M]
    (g : (α : Set.Iio lam) → M →ₗ[S] A α.1)
    (hg : ∀ (α β : Set.Iio lam) (h : α.1 ≤ β.1), (a.map h).comp (g β) = g α) :
    ∃! f : M →ₗ[S] a.limit lam, ∀ α, (a.limitProj α).comp f = g α := by
  let f : M →ₗ[S] a.limit lam :=
    { toFun := fun x => ⟨fun α => g α x, fun α β h => DFunLike.congr_fun (hg α β h) x⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul _ _ _) }
  refine ⟨f, fun _ => LinearMap.ext fun _ => rfl, ?_⟩
  intro f' hf
  apply LinearMap.ext
  intro x
  exact Subtype.ext (funext fun α => DFunLike.congr_fun (hf α) x)

/-- The canonical map from a stage to the inverse limit of its restrictions. -/
def toLimit (lam : I) : A lam →ₗ[S] a.limit lam where
  toFun x := ⟨fun α => a.map α.2.le x, fun _ β h =>
    DFunLike.congr_fun (a.map_comp h β.2.le) x⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

end Limit

section Tower

variable {R : Type w} [Ring R] {δ : Ordinal.{u}}

/-- The successor of a stage below `δ`, as a stage at most `δ`. -/
def nextStage (α : Set.Iic δ) (h : α.1 < δ) : Set.Iic δ :=
  ⟨succ α.1, succ_le_of_lt h⟩

variable {A : Set.Iic δ → Type v} [∀ α, AddCommGroup (A α)]
  [∀ α, Module Rᵐᵒᵖ (A α)] (a : InverseSystem Rᵐᵒᵖ A)

/-- `P α` consists of the pairs `(x,t)` with `a₀,ξ₊₁(t ξ) = x` for every `ξ < α`. -/
def P (α : Set.Iic δ) : Submodule Rᵐᵒᵖ
    (A ⊥ × ((ξ : Set.Iio α) → A (nextStage ξ.1 (lt_of_lt_of_le ξ.2 α.2)))) where
  carrier := {z | ∀ ξ, a.map bot_le (z.2 ξ) = z.1}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy ξ => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx ξ) (hy ξ))
  smul_mem' := fun r _ hx ξ => (map_smul _ _ _).trans (congrArg (r • ·) (hx ξ))

/-- `p α β (x,t) = (x,t ↾ α)`. -/
def p {α β : Set.Iic δ} (h : α ≤ β) : a.P β →ₗ[Rᵐᵒᵖ] a.P α where
  toFun z := ⟨(z.1.1, fun ξ => z.1.2 ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩),
    fun ξ => z.2 ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate modules with their restriction maps. -/
def tower : InverseSystem Rᵐᵒᵖ (fun α => a.P α) where
  map := a.p
  map_self _ := LinearMap.ext fun _ => rfl
  map_comp _ _ := LinearMap.ext fun _ => rfl

/-- The map `f : A α → P α` induced by the bonding maps. -/
def f (α : Set.Iic δ) : A α →ₗ[Rᵐᵒᵖ] a.P α where
  toFun y := ⟨(a.map bot_le y, fun ξ => a.map (succ_le_of_lt ξ.2 : succ ξ.1.1 ≤ α.1) y),
    fun ξ => DFunLike.congr_fun (a.map_comp bot_le (show nextStage ξ.1 (lt_of_lt_of_le ξ.2 α.2) ≤ α
      from succ_le_of_lt (show ξ.1.1 < α.1 from ξ.2))) y⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (funext fun _ => map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (funext fun _ => map_smul _ _ _))

/-- The identification of the initial coordinate module with `A 0`. -/
def PzeroEquiv : a.P ⊥ ≃ₗ[Rᵐᵒᵖ] A ⊥ where
  toFun z := z.1.1
  invFun := a.f ⊥
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun (a.map_self ⊥) z.1.1
    · funext ξ
      exact (not_lt_of_ge (bot_le : (⊥ : Set.Iic δ) ≤ ξ.1) ξ.2).elim
  right_inv y := DFunLike.congr_fun (a.map_self ⊥) y

/-- The last coordinate `π : P (α+1) → A (α+1)`. -/
def π (α : Set.Iic δ) (h : α.1 < δ) : a.P (nextStage α h) →ₗ[Rᵐᵒᵖ] A (nextStage α h) where
  toFun z := z.1.2 ⟨α, lt_succ α.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A section of a successor map gives `a₀α = a₀,α₊₁ ∘ π ∘ s ∘ f = 0`. -/
theorem no_section (α : Set.Iic δ) (h : α.1 < δ)
    (ha : a.map (bot_le : ⊥ ≤ α) ≠ 0)
    (hHom : ∀ g : A α →ₗ[Rᵐᵒᵖ] A (nextStage α h), g = 0) :
    ¬ ∃ s : a.P α →ₗ[Rᵐᵒᵖ] a.P (nextStage α h),
      (a.p (le_succ α.1 : α ≤ nextStage α h)).comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  apply ha
  apply LinearMap.ext
  intro y
  let z := s (a.f α y)
  have h₁ : z.1.1 = a.map bot_le y :=
    congrArg (fun q : a.P α => q.1.1) (DFunLike.congr_fun hs (a.f α y))
  have h₂ : a.π α h z = 0 :=
    DFunLike.congr_fun (hHom ((a.π α h).comp (s.comp (a.f α)))) y
  calc
    a.map bot_le y = z.1.1 := h₁.symm
    _ = a.map bot_le (a.π α h z) := (z.2 ⟨α, lt_succ α.1⟩).symm
    _ = 0 := by rw [h₂, map_zero]

/-- In the union of a compatible family, coordinate ξ is given by stage ξ+1. -/
def glue {lam : Set.Iic δ} (hl : IsSuccLimit lam.1) (z : a.tower.limit lam) : a.P lam := by
  let o : Set.Iio lam := ⟨⊥, hl.bot_lt⟩
  let j (ξ : Set.Iio lam) : Set.Iio lam :=
    ⟨nextStage ξ.1 (lt_of_lt_of_le ξ.2 lam.2), hl.succ_lt ξ.2⟩
  let k (ξ : Set.Iio lam) : Set.Iio (j ξ).1 := ⟨ξ.1, lt_succ ξ.1.1⟩
  refine ⟨((z.1 o).1.1, fun ξ => (z.1 (j ξ)).1.2 (k ξ)), ?_⟩
  intro ξ
  exact ((z.1 (j ξ)).2 (k ξ)).trans
    (congrArg (fun q : a.P o.1 => q.1.1) (z.2 o (j ξ) bot_le))

theorem toLimit_glue {lam : Set.Iic δ} (hl : IsSuccLimit lam.1) (z : a.tower.limit lam) :
    a.tower.toLimit lam (a.glue hl z) = z := by
  apply Subtype.ext
  funext α
  apply Subtype.ext
  apply Prod.ext
  · let o : Set.Iio lam := ⟨⊥, hl.bot_lt⟩
    exact (congrArg (fun q : a.P o.1 => q.1.1) (z.2 o α bot_le)).symm
  · funext ξ
    let j : Set.Iio lam :=
      ⟨nextStage ξ.1 (lt_of_lt_of_le (ξ.2.trans α.2) lam.2), hl.succ_lt (ξ.2.trans α.2)⟩
    let k : Set.Iio j.1 := ⟨ξ.1, lt_succ ξ.1.1⟩
    exact (congrArg (fun q : a.P j.1 => q.1.2 k)
      (z.2 j α (show j.1 ≤ α.1 from succ_le_of_lt (show ξ.1.1 < α.1.1 from ξ.2)))).symm

theorem glue_toLimit {lam : Set.Iic δ} (hl : IsSuccLimit lam.1) (z : a.P lam) :
    a.glue hl (a.tower.toLimit lam z) = z := rfl

/-- The canonical linear equivalence at every nonzero limit stage, including `δ` if it is a limit. -/
def limitEquiv (lam : Set.Iic δ) (hl : IsSuccLimit lam.1) :
    a.P lam ≃ₗ[Rᵐᵒᵖ] a.tower.limit lam :=
  { a.tower.toLimit lam with
    invFun := a.glue hl
    left_inv := a.glue_toLimit hl
    right_inv := a.toLimit_glue hl }

/-- The set-indexed construction in Theorem 1.1, (3) ⇒ (1). -/
theorem continuous_no_sections
    (ha : ∀ (α : Set.Iic δ), α.1 < δ → a.map (bot_le : ⊥ ≤ α) ≠ 0)
    (hHom : ∀ (α : Set.Iic δ) (h : α.1 < δ) (g : A α →ₗ[Rᵐᵒᵖ] A (nextStage α h)), g = 0) :
    (∀ (lam : Set.Iic δ), IsSuccLimit lam.1 → Function.Bijective (a.tower.toLimit lam)) ∧
    (∀ (α : Set.Iic δ) (h : α.1 < δ), ¬ ∃ s : a.P α →ₗ[Rᵐᵒᵖ] a.P (nextStage α h),
      (a.p (le_succ α.1 : α ≤ nextStage α h)).comp s = LinearMap.id) :=
  ⟨fun lam h => (a.limitEquiv lam h).bijective, fun α h => a.no_section α h (ha α h) (hHom α h)⟩

#print axioms existsUnique_limitLift
#print axioms PzeroEquiv
#print axioms limitEquiv
#print axioms no_section
#print axioms continuous_no_sections

end Tower
end InverseSystem
end Cotorsion
