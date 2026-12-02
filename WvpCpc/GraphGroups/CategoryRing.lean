import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.EqToHom

namespace Cotorsion.CategoryRing
open CategoryTheory CategoryTheory.Category FreeAbelianGroup Classical
universe u v
variable (C : Type u) [Category.{v} C]

/-- An arrow of a small category, with its endpoints. -/
structure Arrow where
  src : C
  tgt : C
  hom : src ⟶ tgt

namespace Arrow
variable {C}

def comp (g f : Arrow C) (h : f.tgt = g.src) : Arrow C :=
  ⟨f.src,g.tgt,f.hom ≫ eqToHom h ≫ g.hom⟩

private theorem comp_assoc (k g f : Arrow C) (h : f.tgt = g.src) (h' : g.tgt = k.src) :
    comp (comp k g h') f h = comp k (comp g f h) h' := by
  cases k; cases g; cases f
  cases h; cases h'
  simp [comp]

end Arrow

/-- The integral category ring has one basis element for every arrow and a unit. -/
abbrev BasisGroup := FreeAbelianGroup (Option (Arrow C))

variable {C}

private noncomputable def basisProduct (g : Arrow C) (f : Option (Arrow C)) : BasisGroup C := by
  classical
  exact match f with
  | none => of (some g)
  | some f => if h : f.tgt = g.src then of (some (g.comp f h)) else 0

/-- Left multiplication by an arrow on the free additive group. -/
noncomputable def action (g : Arrow C) : AddMonoid.End (BasisGroup C) :=
  FreeAbelianGroup.lift (basisProduct g)

@[simp] private theorem action_of (g : Arrow C) (f : Option (Arrow C)) :
    action g (of f) = basisProduct g f := FreeAbelianGroup.lift.of _ _

@[simp] theorem action_unitBasis (g : Arrow C) :
    action g (of none) = of (some g) := by rw [action_of]; rfl

theorem action_mul (g f : Arrow C) :
    action g * action f = if h : f.tgt = g.src then action (g.comp f h) else 0 := by
  classical
  split_ifs with h
  · apply FreeAbelianGroup.lift.ext
    intro x
    change action g (action f (of x)) = action _ (of x)
    cases x with
    | none => simp [basisProduct,h]
    | some a =>
      by_cases ha : a.tgt = f.src
      · simp [basisProduct,h,ha,Arrow.comp, Category.assoc]
      · simp [basisProduct,h,ha,Arrow.comp]
  · apply FreeAbelianGroup.lift.ext
    intro x
    change action g (action f (of x)) = 0
    cases x with
    | none => simp [basisProduct,h]
    | some a =>
      by_cases ha : a.tgt = f.src <;> simp [basisProduct,h,ha,Arrow.comp]

private noncomputable def basisAction : Option (Arrow C) → AddMonoid.End (BasisGroup C)
  | none => 1
  | some g => action g

/-- The regular representation of the additive basis. -/
noncomputable def regular : BasisGroup C →+ AddMonoid.End (BasisGroup C) :=
  FreeAbelianGroup.lift basisAction

@[simp] theorem regular_apply_unitBasis (x : BasisGroup C) : regular x (of none) = x := by
  induction x using FreeAbelianGroup.induction_on with
  | C0 => simp
  | C1 g => cases g <;> simp [regular,basisAction,basisProduct]
  | Cn g h => simpa only [map_neg, AddMonoidHom.neg_apply] using congrArg Neg.neg h
  | Cp x y hx hy =>
    rw [map_add]
    change regular x (of none) + regular y (of none) = x + y
    rw [hx,hy]

theorem regular_injective : Function.Injective (regular (C := C)) :=
  fun _ _ h => by simpa using congrArg (fun f : AddMonoid.End (BasisGroup C) => f (of none)) h

private theorem basisProduct_mem (g f : Option (Arrow C)) :
    basisAction g * basisAction f ∈ Set.range (regular (C := C)) := by
  cases g with
  | none => exact ⟨of f, (lift.of _ _).trans (one_mul _).symm⟩
  | some g =>
    cases f with
    | none => exact ⟨of (some g), (lift.of _ _).trans (mul_one _).symm⟩
    | some f =>
      change action g * action f ∈ _
      rw [action_mul]
      split_ifs with h
      · exact ⟨of (some (g.comp f h)), lift.of _ _⟩
      · exact ⟨0,map_zero _⟩

private theorem regular_mul_mem (x y : BasisGroup C) :
    regular x * regular y ∈ Set.range (regular (C := C)) := by
  induction x using FreeAbelianGroup.induction_on with
  | C0 => exact ⟨0,by simp⟩
  | C1 g =>
    induction y using FreeAbelianGroup.induction_on with
    | C0 => exact ⟨0,by simp⟩
    | C1 f => simpa only [regular, lift.of] using basisProduct_mem g f
    | Cn f ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨-t, by rw [map_neg, map_neg, mul_neg, ht]⟩
    | Cp a b ha hb =>
      obtain ⟨t,ht⟩ := ha
      obtain ⟨s,hs⟩ := hb
      exact ⟨t+s, by rw [map_add, map_add, mul_add, ht, hs]⟩
  | Cn g ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨-t, by rw [map_neg, map_neg, neg_mul, ht]⟩
  | Cp a b ha hb =>
    obtain ⟨t,ht⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨t+s, by rw [map_add, map_add, add_mul, ht, hs]⟩

variable (C) in
/-- The ring `ℤ[C]` in the regular representation. -/
noncomputable def ring : Subring (AddMonoid.End (BasisGroup C)) where
  carrier := Set.range regular
  one_mem' := ⟨of none, lift.of _ _⟩
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := fun ⟨x,hx⟩ ⟨y,hy⟩ => ⟨x+y,by rw [map_add, hx, hy]⟩
  neg_mem' := fun ⟨x,hx⟩ => ⟨-x,by rw [map_neg,hx]⟩
  mul_mem' := fun ⟨x,hx⟩ ⟨y,hy⟩ => hx ▸ hy ▸ regular_mul_mem x y

variable (C) in
/-- The additive basis of `ℤ[C]` consists of the arrows of `C` and an extra unit. -/
noncomputable def additiveEquiv : BasisGroup C ≃+ ring C :=
  AddEquiv.ofBijective (regular.codRestrict (ring C).toAddSubgroup (fun x => ⟨x,rfl⟩))
    ⟨fun _ _ h => regular_injective (congrArg Subtype.val h),
      fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩

end Cotorsion.CategoryRing
