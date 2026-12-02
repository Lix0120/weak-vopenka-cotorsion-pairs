import WvpCpc.OneRing.Algebra
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.CategoryTheory.Types

namespace Cotorsion.OneRing
open CategoryTheory CategoryRing Classical Opposite
universe u
variable {C : Type u} [SmallCategory C]

abbrev Keys (P : Cᵒᵖ ⥤ Type u) := Σ c : C, P.obj (op c)

abbrev Realization (P : Cᵒᵖ ⥤ Type u) := Vector (Keys P)

variable (P : Cᵒᵖ ⥤ Type u)

noncomputable def pullBasis (a : Arrow C) (v : Keys P) : Realization P :=
  if h : a.tgt = v.1 then delta ⟨a.src,P.map (a.hom ≫ eqToHom h).op v.2⟩ else 0

noncomputable def pull : Option (Arrow C) → Module.End k (Realization P)
  | none => 1
  | some a => Finsupp.linearCombination k (pullBasis P a)

@[simp] theorem pull_delta (a : Arrow C) (v : Keys P) :
    pull P (some a) (delta v) = pullBasis P a v := by simp [pull,delta]

@[simp] theorem pull_none : pull P none = 1 := rfl

theorem pull_comp (g f : Arrow C) : pull P (some f) * pull P (some g) =
    if h : f.tgt = g.src then pull P (some (g.comp f h)) else 0 := by
  classical
  obtain ⟨A,B,f⟩ := f
  obtain ⟨D,E,g⟩ := g
  split_ifs with h <;> apply linear_ext <;> rintro ⟨V,v⟩
  · change B = D at h
    subst D
    by_cases hV : E = V
    · subst V
      simp [LinearMap.mul_apply,pullBasis,Arrow.comp,FunctorToTypes.map_comp_apply]
    · simp [LinearMap.mul_apply,pullBasis,Arrow.comp,hV]
  · change ¬ B = D at h
    by_cases hV : E = V
    · subst V
      simp [LinearMap.mul_apply,pullBasis,h]
    · simp [LinearMap.mul_apply,pullBasis,hV]

noncomputable def representation : algebra C →ₐ[k] (Module.End k (Realization P))ᵐᵒᵖ :=
  lift (fun a => MulOpposite.op (pull P a)) rfl fun g f => by
    apply MulOpposite.unop_injective
    change pull P (some f) * pull P (some g) = _
    rw [pull_comp]
    split_ifs <;> rfl

noncomputable def rightAction : (algebra C)ᵐᵒᵖ →+* Module.End k (Realization P) :=
  (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op (representation P).toRingHom)

noncomputable instance : Module (algebra C)ᵐᵒᵖ (Realization P) :=
  Module.compHom _ (rightAction P)

@[simp] theorem element_smul (a : Option (Arrow C)) (v : Realization P) :
    MulOpposite.op (element a) • v = pull P a v := by
  change (MulOpposite.unop (representation P (element a))) v = _
  rw [representation,lift_element]
  rfl

@[simp] theorem coeff_smul (c : k) (a : algebra C) (v : Realization P) :
    MulOpposite.op (c • a) • v = c • (MulOpposite.op a • v) := by
  change MulOpposite.unop (representation P (c • a)) v = c • MulOpposite.unop (representation P a) v
  have hs : representation P (c • a) = c • representation P a := (representation P).toLinearMap.map_smul _ _
  rw [hs]
  rfl

end Cotorsion.OneRing
