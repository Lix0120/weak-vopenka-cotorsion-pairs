import WvpCpc.Precover.Subadditive
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.ZMod.Basic

namespace Cotorsion
open Function Set
universe u v
noncomputable section

/-- A basis restricting to basis vectors or zero. -/
structure PointedBasis (D : Type u) [Preorder D] where
  B : D → Type v
  point : ∀ {i j : D}, i ≤ j → B j → Option (B i)
  point_self : ∀ i (b : B i), point (le_refl i) b = some b
  point_comp : ∀ {i j k : D} (h : i ≤ j) (g : j ≤ k) (b : B k),
    point (h.trans g) b = (point g b).bind (point h)

namespace PointedBasis
variable {D : Type u} [Preorder D] (P : PointedBasis.{u,v} D)

abbrev Vec (i : D) := P.B i →₀ ZMod 2

def push {i j : D} (h : i ≤ j) : P.Vec j →ₗ[ZMod 2] P.Vec i :=
  Finsupp.lsum (ZMod 2) fun b => (P.point h b).elim 0 (fun a => Finsupp.lsingle a)

theorem push_single {i j : D} (h : i ≤ j) (b : P.B j) (x : ZMod 2) :
    P.push h (Finsupp.single b x) = (P.point h b).elim 0 (fun a => Finsupp.single a x) := by
  rw [push,Finsupp.lsum_single]
  cases P.point h b <;> rfl

@[simp] theorem push_self (i : D) (x : P.Vec i) : P.push (le_refl i) x = x := by
  have he : P.push (le_refl i) = LinearMap.id := Finsupp.lhom_ext fun b v => by rw [P.push_single,P.point_self]; rfl
  rw [he]; rfl

theorem push_comp {i j k : D} (h : i ≤ j) (g : j ≤ k) (x : P.Vec k) :
    P.push h (P.push g x) = P.push (h.trans g) x := by
  have he : (P.push h).comp (P.push g) = P.push (h.trans g) := by
    apply Finsupp.lhom_ext
    intro a x
    rw [LinearMap.comp_apply,P.push_single g,P.push_single (h.trans g),P.point_comp h g]
    cases e : P.point g a with
    | none => exact map_zero (P.push h)
    | some c => exact P.push_single h c x
  exact DFunLike.congr_fun he x

def linearSystem : InverseSets D where
  obj := P.Vec
  res h := P.push h
  res_self := P.push_self
  res_comp := P.push_comp

def mask {a i : D} (h : a ≤ i) (b : P.B a) : P.Vec i →ₗ[ZMod 2] P.Vec i := by
  classical
  exact { toFun := Finsupp.filter (fun k => P.point h k = some b)
          map_add' := fun _ _ => Finsupp.filter_add
          map_smul' := fun _ _ => Finsupp.filter_smul }

theorem mask_apply {a i : D} (h : a ≤ i) (b : P.B a) (x : P.Vec i) (k : P.B i) [Decidable (P.point h k = some b)] :
    P.mask h b x k = if P.point h k = some b then x k else 0 := by
  classical
  by_cases e : P.point h k = some b <;> simp [mask,Finsupp.filter_apply,e]

theorem mask_single {a i : D} (h : a ≤ i) (b : P.B a) (k : P.B i) (x : ZMod 2) [Decidable (P.point h k = some b)] :
    P.mask h b (Finsupp.single k x) = if P.point h k = some b then Finsupp.single k x else 0 := by
  classical
  by_cases e : P.point h k = some b
  · simp only [if_pos e]
    exact Finsupp.filter_single_of_pos _ e
  · simp only [if_neg e]
    exact Finsupp.filter_single_of_neg _ e

theorem mask_idem {a i : D} (h : a ≤ i) (b : P.B a) (x : P.Vec i) :
    P.mask h b (P.mask h b x) = P.mask h b x := by
  classical
  ext k; by_cases e : P.point h k = some b <;> simp [P.mask_apply,e]

theorem mask_push {a i j : D} (h : a ≤ i) (g : i ≤ j) (b : P.B a) (x : P.Vec j) :
    P.mask h b (P.push g x) = P.push g (P.mask (h.trans g) b x) := by
  classical
  have he : (P.mask h b).comp (P.push g) = (P.push g).comp (P.mask (h.trans g) b) := by
    apply Finsupp.lhom_ext
    intro k v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,P.push_single g,P.mask_single (h.trans g),P.point_comp h g]
    cases e : P.point g k with
    | none => simp
    | some c =>
      by_cases ec : P.point h c = some b <;> simp [P.mask_single,P.push_single,e,ec]
  exact DFunLike.congr_fun he x

theorem mask_nested {a i j : D} (h : a ≤ i) (g : i ≤ j) {b : P.B a} {c : P.B i}
    (hc : P.point h c = some b) (x : P.Vec j) :
    P.mask g c (P.mask (h.trans g) b x) = P.mask g c x := by
  classical
  ext k
  by_cases e : P.point g k = some c
  · have ek : P.point (h.trans g) k = some b := by rw [P.point_comp h g,e]; exact hc
    simp [P.mask_apply,e,ek]
  · simp [P.mask_apply,e]

theorem finite_masks {a i : D} (h : a ≤ i) (x : P.Vec i) : {b | P.mask h b x ≠ 0}.Finite := by
  classical
  apply ((x.support.finite_toSet.image (P.point h)).preimage (f := some) (Option.some_injective _).injOn).subset
  intro b hb
  by_contra hn
  apply hb
  ext k
  by_cases e : P.point h k = some b
  · have hx : k ∉ x.support := fun hk => hn ⟨k,hk,e⟩
    simp [P.mask_apply,e,Finsupp.not_mem_support_iff.mp hx]
  · simp [P.mask_apply,e]

/-- After choosing an origin in each torsor, the translations satisfy the cocycle identity. -/
structure Translations where
  shift : ∀ {i j : D}, i ≤ j → P.Vec i
  shift_self : ∀ i, shift (le_refl i) = 0
  shift_comp : ∀ {i j k : D} (h : i ≤ j) (g : j ≤ k), shift (h.trans g) = P.push h (shift g) + shift h

namespace Translations
variable {P} (T : P.Translations)

def system : InverseSets D where
  obj := P.Vec
  res h x := P.push h x + T.shift h
  res_self i x := by dsimp; rw [P.push_self,T.shift_self,add_zero]
  res_comp h g x := by dsimp; rw [map_add,P.push_comp h g,T.shift_comp h g,add_assoc]

end Translations
end PointedBasis
end
end Cotorsion
