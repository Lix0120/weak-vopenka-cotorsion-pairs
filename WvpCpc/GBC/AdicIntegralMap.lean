import WvpCpc.GBC.AdicIntegralVectors

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section
variable {I J : M}

theorem integral_zero : integral N (0 : IntegralVector N I)=0 := by
  apply vector_ext N; intro i
  rw [coord_integral,FreeModule.coeff_zero,coord_zero]
  exact map_zero (integerHom N)

theorem integral_add (x y : IntegralVector N I) : integral N (x+y)=integral N x+integral N y := by
  apply vector_ext N; intro i
  rw [coord_add,coord_integral,coord_integral,coord_integral,FreeModule.coeff_add]
  exact map_add (integerHom N) _ _

theorem integral_smul (a : (Coefficients.integer N).Element) (x : IntegralVector N I) :
    integral N (a • x)=scale N (integerHom N (coefficientInteger N a)) (integral N x) := by
  apply vector_ext N; intro i
  rw [coord_scale,coord_integral,coord_integral,FreeModule.coeff_smul]
  exact map_mul (integerHom N) _ _

private theorem integralMap_exists (I : M) : ∃ f, Linear h (carrier N) (FreeModule.fields (Coefficients.integer N) I) (vectorFields N I) f ∧
    ∀ x : IntegralVector N I, h.value f x.1=(integral N x).1 := by
  obtain ⟨_,f,ff,ev,_⟩ := (integralCode_class N).onSet h (FreeModule.coefficients (Coefficients.integer N) I)
  have fv (x : IntegralVector N I) : h.value f x.1=(integral N x).1 := ev _ x.2
  refine ⟨f,⟨h.IsFunction_of_values ff (fun x hx => (fv ⟨x,hx⟩).symm ▸ (integral N (⟨x,hx⟩ : IntegralVector N I)).2),?_,?_⟩,fv⟩
  · intro a ha b hb
    let x : IntegralVector N I := ⟨a,ha⟩
    let y : IntegralVector N I := ⟨b,hb⟩
    exact (fv (x+y)).trans ((congrArg Subtype.val (integral_add N x y)).trans (congrArg₂ (h.bin (vectorFields N I 2)) (fv x).symm (fv y).symm))
  · intro a ha b hb
    let x : IntegralVector N I := ⟨b,hb⟩
    let z : (Coefficients.integer N).Element := ⟨a,ha⟩
    exact (fv (z • x)).trans ((congrArg Subtype.val (integral_smul N z x)).trans ((vectorFields_smul N (coefficientInteger N z) (integral N x)).symm.trans (congrArg (h.bin (vectorFields N I 3) a) (fv x).symm)))

def integralMap (I : M) := (integralMap_exists N I).choose
theorem integralMap_linear (I : M) : Linear h (carrier N) (FreeModule.fields (Coefficients.integer N) I) (vectorFields N I) (integralMap N I) :=
  (integralMap_exists N I).choose_spec.1
theorem integralMap_val (x : IntegralVector N I) : h.value (integralMap N I) x.1=(integral N x).1 := (integralMap_exists N I).choose_spec.2 x

theorem integral_basis (i : FreeModule.Point (r:=r) I) :
    integral N (FreeModule.basisVector (Coefficients.integer N) i)= FreeModule.basisVector (coefficients N) i := by
  classical
  apply vector_ext N; intro j
  rw [coord_integral,FreeModule.coeff_basis]
  change integerHom N (coefficientInteger N _)=(coefficientEquiv N).symm (FreeModule.coeff (coefficients N) _ _)
  rw [FreeModule.coeff_basis]
  by_cases e : i=j
  · simp only [if_pos e]; exact map_one (integerHom N)
  · simp only [if_neg e]; exact map_zero (integerHom N)


end
end Cotorsion.GBC.InternalPadic
