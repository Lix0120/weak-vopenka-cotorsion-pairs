import WvpCpc.Coherent.Lifts
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Finsupp.Pi

namespace Cotorsion.Coherent
open LinearMap Cardinal
universe u
variable {A U X : Type u} [Ring A] [AddCommGroup U] [Module A U] [AddCommGroup X] [Module A X]
noncomputable section

private theorem retract_apply (i : X →ₗ[A] U) (p : U →ₗ[A] X) (h : p.comp i = LinearMap.id) (x : X) : p (i x) = x := LinearMap.congr_fun h x

def complement (i : X →ₗ[A] U) (p : U →ₗ[A] X) (h : p.comp i = LinearMap.id) :
    U ≃ₗ[A] X × (LinearMap.ker p) where
  toFun u := (p u,⟨u-i (p u),by rw [LinearMap.mem_ker,map_sub,retract_apply i p h,sub_self]⟩)
  invFun v := i v.1 + v.2.val
  left_inv u := by simp
  right_inv v := by
    ext1
    · simp [map_add,retract_apply i p h,v.2.prop]
    · apply Subtype.ext
      change i v.1 + v.2.val - i (p (i v.1 + v.2.val)) = _
      simp [map_add,retract_apply i p h,v.2.prop]
  map_add' v w := Prod.ext (map_add _ _ _) (Subtype.ext (by change v+w-i (p (v+w)) = _; rw [map_add,map_add]; change _ = (v-i (p v))+(w-i (p w)); abel))
  map_smul' a v := Prod.ext (map_smul _ _ _) (Subtype.ext (by change a • v-i (p (a • v)) = _; rw [map_smul,map_smul]; exact (smul_sub _ _ _).symm))

def finsuppProd (I : Type u) : (I →₀ (X × U)) ≃ₗ[A] ((I →₀ X) × (I →₀ U)) := by
  let f := (Finsupp.mapRange.linearMap (α := I) (LinearMap.fst A X U)).prod
    (Finsupp.mapRange.linearMap (α := I) (LinearMap.snd A X U))
  let g := (Finsupp.mapRange.linearMap (α := I) (LinearMap.inl A X U)).coprod
    (Finsupp.mapRange.linearMap (α := I) (LinearMap.inr A X U))
  refine LinearEquiv.ofLinear f g ?_ ?_
  · apply LinearMap.ext
    intro v
    exact Prod.ext (Finsupp.ext (fun j => by change v.1 j + 0 = v.1 j; simp))
      (Finsupp.ext (fun j => by change 0 + v.2 j = v.2 j; simp))
  · apply LinearMap.ext
    intro v
    exact Finsupp.ext (fun j => Prod.ext (by change (v j).1 + 0 = _; simp) (by change 0 + (v j).2 = _; simp))

def addOne (I : Type u) [Infinite I] : (X × (I →₀ X)) ≃ₗ[A] (I →₀ X) := by
  let h : PUnit.{u+1} ⊕ I ≃ I := Cardinal.eq.mp (by
    rw [Cardinal.mk_sum,Cardinal.mk_punit,Cardinal.lift_id,Cardinal.lift_id,Cardinal.add_eq_right (aleph0_le_mk I) (one_le_aleph0.trans (aleph0_le_mk I))]) |>.some
  exact ((Finsupp.LinearEquiv.finsuppUnique A X PUnit.{u+1}).symm.prod (LinearEquiv.refl A _)) ≪≫ₗ
    (Finsupp.sumFinsuppLEquivProdFinsupp A).symm ≪≫ₗ Finsupp.lcongr h (LinearEquiv.refl A X)

def absorb (I : Type u) [Infinite I] (i : X →ₗ[A] U) (p : U →ₗ[A] X) (h : p.comp i = LinearMap.id) :
    (X × (I →₀ U)) ≃ₗ[A] (I →₀ U) := by
  let e := Finsupp.lcongr (Equiv.refl I) (complement i p h) ≪≫ₗ finsuppProd (A := A) I
  exact (LinearEquiv.refl A X).prod e ≪≫ₗ (LinearEquiv.prodAssoc A _ _ _).symm ≪≫ₗ
    (addOne (A := A) I).prod (LinearEquiv.refl A _) ≪≫ₗ e.symm

end
end Cotorsion.Coherent
