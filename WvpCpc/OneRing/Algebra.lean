import WvpCpc.GraphGroups.CategoryRing
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.ZMod.Basic

namespace Cotorsion.OneRing
open CategoryTheory CategoryRing Classical
universe u
variable {C : Type u} [SmallCategory C]

abbrev k := ZMod 2
abbrev Vector (X : Type*) := X →₀ k
noncomputable def delta {X : Type*} (x : X) : Vector X := Finsupp.single x 1

theorem linear_ext {X V : Type*} [AddCommMonoid V] [Module k V] {f g : Vector X →ₗ[k] V}
    (h : ∀ x, f (delta x) = g (delta x)) : f = g := by
  apply Finsupp.lhom_ext
  intro x a
  have hs : Finsupp.single x a = a • delta x := by simp [delta,Finsupp.smul_single']
  rw [hs,map_smul,map_smul,h]

noncomputable def basisMul (b a : Option (Arrow C)) : Vector (Option (Arrow C)) := by
  classical
  exact match b,a with
  | none,a => delta a
  | b,none => delta b
  | some g,some f => if h : f.tgt = g.src then delta (.some (g.comp f h)) else 0

noncomputable def action (b : Option (Arrow C)) : Module.End k (Vector (Option (Arrow C))) :=
  Finsupp.linearCombination k (basisMul b)

@[simp] theorem action_delta (b a : Option (Arrow C)) : action b (delta a) = basisMul b a := by
  simp [action,delta]

@[simp] theorem action_none : action (none : Option (Arrow C)) = 1 :=
  linear_ext fun a => by rw [action_delta]; cases a <;> rfl

theorem action_mul (g f : Arrow C) :
    action (some g) * action (some f) =
      if h : f.tgt = g.src then action (some (g.comp f h)) else 0 := by
  classical
  split_ifs with h <;> apply linear_ext <;> intro a <;> cases a with
  | none => simp [LinearMap.mul_apply, basisMul,h,Arrow.comp]
  | some a =>
    by_cases ha : a.tgt = f.src <;> simp [LinearMap.mul_apply,basisMul,h,ha,Arrow.comp]

noncomputable def regular : Vector (Option (Arrow C)) →ₗ[k] Module.End k (Vector (Option (Arrow C))) :=
  Finsupp.linearCombination k action

@[simp] theorem regular_delta (a : Option (Arrow C)) : regular (delta a) = action a := by
  simp [regular,delta]

theorem regular_injective : Function.Injective (regular (C := C)) := by
  have h : (LinearMap.applyₗ (R := k) (M := Vector (Option (Arrow C))) (delta none)).comp
        regular = LinearMap.id := by
    apply linear_ext
    intro a
    change regular (delta a) (delta none) = delta a
    rw [regular_delta,action_delta]
    cases a <;> rfl
  intro x y he
  exact (LinearMap.congr_fun h x).symm.trans ((congrArg (fun t : Module.End k _ => t (delta none)) he).trans
    (LinearMap.congr_fun h y))

private theorem action_mul_mem (b a : Option (Arrow C)) : action b * action a ∈ LinearMap.range regular := by
  cases b with
  | none => exact ⟨delta a,by simp⟩
  | some g =>
    cases a with
    | none => exact ⟨delta (some g),by simp⟩
    | some f =>
      rw [action_mul]
      split_ifs with h
      · exact ⟨_,regular_delta _⟩
      · exact (LinearMap.range regular).zero_mem

private theorem regular_mul_mem (x y : Vector (Option (Arrow C))) :
    regular x * regular y ∈ LinearMap.range regular := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => rw [map_add,add_mul]; exact add_mem hx hy
  | hsingle b r =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd x y hx hy => rw [map_add,mul_add]; exact add_mem hx hy
    | hsingle a s =>
      classical
      simpa [regular,smul_mul_assoc,mul_smul_comm] using
        (LinearMap.range regular).smul_mem s ((LinearMap.range regular).smul_mem r (action_mul_mem b a))

/-- The algebra with basis the arrows of C and one unit. -/
noncomputable def algebra (C : Type u) [SmallCategory C] :
    Subalgebra k (Module.End k (Vector (Option (Arrow C)))) :=
  Submodule.toSubalgebra (LinearMap.range regular)
    ⟨delta none,by simp⟩ (by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact regular_mul_mem x y)

noncomputable def basisEquiv : Vector (Option (Arrow C)) ≃ₗ[k] algebra C :=
  LinearEquiv.ofInjective regular regular_injective

noncomputable def element (a : Option (Arrow C)) : algebra C := basisEquiv (delta a)

@[simp] theorem element_val (a : Option (Arrow C)) : (element a : Module.End k _) = action a :=
  regular_delta a

@[simp] theorem element_none : element (none : Option (Arrow C)) = 1 := Subtype.ext (by simp)

theorem element_mul (g f : Arrow C) : element (some g) * element (some f) =
    if h : f.tgt = g.src then element (some (g.comp f h)) else 0 := by
  classical
  apply Subtype.ext
  change (element (some g)).val * (element (some f)).val = _
  rw [element_val,element_val,action_mul]
  split_ifs <;> simp

theorem algebra_induction {P : algebra C → Prop} (x : algebra C)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (a : Option (Arrow C)) (c : k), P (c • element a)) : P x := by
  obtain ⟨v,rfl⟩ := basisEquiv.surjective x
  induction v using Finsupp.induction_linear with
  | h0 => simpa using hz
  | hadd x y hx hy => simpa using ha _ _ hx hy
  | hsingle a c =>
    have he : Finsupp.single a c = c • delta a := by simp [delta,Finsupp.smul_single']
    rw [he,map_smul]
    exact hs a c

variable {A : Type*} [Ring A] [Algebra k A]

/-- A representation of the arrows extends to a homomorphism of algebras. -/
noncomputable def lift (f : Option (Arrow C) → A) (hu : f none = 1)
    (hc : ∀ g p : Arrow C, f (some g) * f (some p) =
      if h : p.tgt = g.src then f (some (g.comp p h)) else 0) : algebra C →ₐ[k] A := by
  let L := (Finsupp.linearCombination k f).comp (basisEquiv (C := C)).symm.toLinearMap
  have hv (b : Option (Arrow C)) : L (element b) = f b := by simp [L,element,delta]
  have h1 : L 1 = 1 := by rw [← element_none,hv,hu]
  refine AlgHom.ofLinearMap L h1 ?_
  intro x y
  induction x using algebra_induction with
  | hz => simp
  | ha x x' hx hx' => rw [add_mul,map_add,hx,hx',map_add,add_mul]
  | hs a c =>
    induction y using algebra_induction with
    | hz => simp
    | ha y y' hy hy' => rw [mul_add,map_add,hy,hy',map_add,mul_add]
    | hs b d =>
      simp only [smul_mul_assoc,mul_smul_comm,map_smul]
      congr 2
      cases a with
      | none => simp [h1,hv]
      | some g =>
        cases b with
        | none => simp [h1,hv]
        | some p =>
          rw [element_mul,hv,hv,hc]
          split_ifs <;> simp [hv]

@[simp] theorem lift_element (f : Option (Arrow C) → A) (hu hc) (a : Option (Arrow C)) :
    lift f hu hc (element a) = f a := by simp [lift,AlgHom.ofLinearMap,element,delta]

end Cotorsion.OneRing
