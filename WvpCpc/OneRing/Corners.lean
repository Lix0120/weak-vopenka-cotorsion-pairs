import WvpCpc.OneRing.ModuleMaps

namespace Cotorsion.OneRing
open CategoryTheory Opposite Classical
universe u
variable {C : Type u} [SmallCategory C]
noncomputable def arr {i j : C} (a : i ⟶ j) : (algebra C)ᵐᵒᵖ :=
  MulOpposite.op (element (some ⟨i,j,a⟩))

theorem arr_mul {i j l : C} (a : i ⟶ j) (b : j ⟶ l) : arr a * arr b = arr (a ≫ b) := by
  apply MulOpposite.unop_injective
  change element _ * element _ = element _
  rw [element_mul]
  simp [CategoryRing.Arrow.comp]

theorem arr_mul_zero {i j l m : C} (a : i ⟶ j) (b : l ⟶ m) (h : j ≠ l) : arr a * arr b = 0 := by
  apply MulOpposite.unop_injective
  change element _ * element _ = 0
  rw [element_mul]
  simp [h]

variable (X : Type*) [AddCommGroup X] [Module (algebra C)ᵐᵒᵖ X]

def corner (i : C) : AddSubgroup X where
  carrier := {v | arr (𝟙 i) • v = v}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => (smul_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := fun {x} hx => (smul_neg _ x).trans (congrArg Neg.neg hx)

noncomputable def cornerPull {i j : C} (a : i ⟶ j) : corner X j →+ corner X i where
  toFun v := ⟨arr a • v.val,by change arr (𝟙 i) • (arr a • v.val) = _; rw [← mul_smul,arr_mul,Category.id_comp]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

@[simp] theorem cornerPull_self {i : C} (v : corner X i) : cornerPull X (𝟙 i) v = v := Subtype.ext v.prop

theorem cornerPull_comp {i j l : C} (a : i ⟶ j) (b : j ⟶ l) (v : corner X l) :
    cornerPull X a (cornerPull X b v) = cornerPull X (a ≫ b) v := by
  apply Subtype.ext
  change arr a • (arr b • v.val) = arr (a ≫ b) • v.val
  rw [← mul_smul,arr_mul]

theorem corner_smul_wrong {i j l : C} (a : i ⟶ j) (v : corner X l) (h : j ≠ l) :
    arr a • v.val = 0 := by
  rw [← (show arr (𝟙 l) • v.val = v.val from v.prop),← mul_smul,arr_mul_zero _ _ h,zero_smul]

variable {X} {P : Cᵒᵖ ⥤ Type u}

@[simp] theorem arr_delta {i j : C} (a : i ⟶ j) (v : P.obj (op j)) :
    arr a • (delta ⟨j,v⟩ : Realization P) = delta ⟨i,P.map a.op v⟩ := by
  rw [arr,element_smul,pull_delta]
  simp [pullBasis]

noncomputable def cornerDelta (i : C) (v : P.obj (op i)) : corner (Realization P) i :=
  ⟨delta ⟨i,v⟩,by change arr (𝟙 i) • (delta ⟨i,v⟩ : Realization P) = _; simp⟩

end Cotorsion.OneRing
