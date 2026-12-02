import WvpCpc.Tower.Surjective
import Mathlib.Algebra.Exact

namespace Cotorsion.InverseSystem

open Order

universe i u v w

section Kernels

variable {S : Type w} [Ring S] {I : Type i} [PartialOrder I] [OrderBot I]
  {A : I → Type v} [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)]
  (a : InverseSystem S A)

/-- The kernel of the map from stage `α` to stage zero. -/
def K (α : I) : Submodule S (A α) := LinearMap.ker (a.map (bot_le : ⊥ ≤ α))

theorem K_bot : a.K ⊥ = ⊥ := by
  rw [K, a.map_self, LinearMap.ker_id]

private theorem map_bot_apply {α β : I} (h : α ≤ β) (x : A β) :
    a.map (bot_le : ⊥ ≤ β) x = a.map bot_le (a.map h x) :=
  (DFunLike.congr_fun (a.map_comp bot_le h) x).symm

/-- The restriction of a bonding map to the kernels. -/
def kernelMap {α β : I} (h : α ≤ β) : a.K β →ₗ[S] a.K α where
  toFun x := ⟨a.map h x.1, (a.map_bot_apply h x.1).symm.trans x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def kernelTower : InverseSystem S (fun α => a.K α) where
  map := a.kernelMap
  map_self α := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (a.map_self α) x.1)
  map_comp h k := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (a.map_comp h k) x.1)

theorem kernelMap_surjective_of_surjective {α β : I} (h : α ≤ β)
    (hs : Function.Surjective (a.map h)) : Function.Surjective (a.kernelMap h) := by
  intro x
  obtain ⟨y, hy⟩ := hs x.1
  have h₀ : a.map (bot_le : ⊥ ≤ β) y = 0 := by
    rw [a.map_bot_apply h, hy]
    exact x.2
  exact ⟨⟨y, h₀⟩, Subtype.ext hy⟩

/-- The inclusion of the kernel of `a.map h` into the kernel at stage `β`. -/
def kernelInclusion {α β : I} (h : α ≤ β) : LinearMap.ker (a.map h) →ₗ[S] a.K β where
  toFun x := ⟨x.1, by
    change a.map (bot_le : ⊥ ≤ β) x.1 = 0
    rw [a.map_bot_apply h, (show a.map h x.1 = 0 from x.2), map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_exact {α β : I} (h : α ≤ β) :
    Function.Injective (a.kernelInclusion h) ∧ Function.Exact (a.kernelInclusion h) (a.kernelMap h) := by
  refine ⟨fun _ _ e => Subtype.ext (congrArg (fun y : a.K β => y.1) e), ?_⟩
  intro y
  constructor
  · intro hy
    exact ⟨⟨y.1, congrArg Subtype.val hy⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext x.2

/-- The canonical map on the kernels is an isomorphism at every nonzero stage
where the canonical map on the original modules is an isomorphism. -/
theorem kernel_toLimit_bijective {lam : I} (hl : ⊥ < lam)
    (ha : Function.Bijective (a.toLimit lam)) : Function.Bijective (a.kernelTower.toLimit lam) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply ha.1
    apply Subtype.ext
    funext α
    exact congrArg (fun z : a.kernelTower.limit lam => (z.1 α).1) he
  · intro z
    let z' : a.limit lam := ⟨fun α => (z.1 α).1, fun α β h => congrArg Subtype.val (z.2 α β h)⟩
    obtain ⟨y, hy⟩ := ha.2 z'
    let o : Set.Iio lam := ⟨⊥, hl⟩
    have hy₀ : a.map bot_le y = (z.1 o).1 := congrArg (fun q : a.limit lam => q.1 o) hy
    have hz₀ : (z.1 o).1 = 0 := by
      have hk : a.map (le_refl (⊥ : I)) (z.1 o).1 = 0 := (z.1 o).2
      rwa [a.map_self, LinearMap.id_apply] at hk
    refine ⟨⟨y, hy₀.trans hz₀⟩, Subtype.ext ?_⟩
    funext α
    exact Subtype.ext (congrArg (fun q : a.limit lam => q.1 α) hy)

noncomputable def kernelLimitEquiv {lam : I} (hl : ⊥ < lam)
    (ha : Function.Bijective (a.toLimit lam)) :
    a.K lam ≃ₗ[S] a.kernelTower.limit lam :=
  LinearEquiv.ofBijective _ (a.kernel_toLimit_bijective hl ha)

end Kernels

section Ordinal

variable {R : Type w} [Ring R] {δ : Ordinal.{u}} {A : Set.Iic δ → Type v}
  [∀ α, AddCommGroup (A α)] [∀ α, Module Rᵐᵒᵖ (A α)] (a : InverseSystem Rᵐᵒᵖ A)

/-- Corollary 1.2, the kernel tower and its short exact sequences. -/
theorem continuous_kernels
    (hlim : ∀ lam : Set.Iic δ, IsSuccLimit lam.1 → Function.Bijective (a.toLimit lam))
    (hsucc : ∀ (α : Set.Iic δ) (h : α.1 < δ),
      Function.Surjective (a.map (α := α) (β := nextStage α h) (le_succ α.1))) :
    a.K ⊥ = ⊥ ∧
    (∀ {α β : Set.Iic δ} (h : α ≤ β), Function.Surjective (a.kernelMap h)) ∧
    (∀ (lam : Set.Iic δ), IsSuccLimit lam.1 → Function.Bijective (a.kernelTower.toLimit lam)) ∧
    (∀ (α : Set.Iic δ) (h : α.1 < δ),
      let h' : α ≤ nextStage α h := le_succ α.1
      Function.Injective (a.kernelInclusion h') ∧
      Function.Exact (a.kernelInclusion h') (a.kernelMap h') ∧
      Function.Surjective (a.kernelMap h')) := by
  refine ⟨a.K_bot, fun h => a.kernelMap_surjective_of_surjective h (a.surjective hlim hsucc h),
    fun lam h => a.kernel_toLimit_bijective h.bot_lt (hlim lam h), ?_⟩
  intro α h
  let h' : α ≤ nextStage α h := le_succ α.1
  exact ⟨(a.kernel_exact h').1, (a.kernel_exact h').2, a.kernelMap_surjective_of_surjective h' (hsucc α h)⟩

end Ordinal

#print axioms continuous_kernels
#print axioms K_bot
#print axioms kernel_exact
#print axioms kernelLimitEquiv

end Cotorsion.InverseSystem
