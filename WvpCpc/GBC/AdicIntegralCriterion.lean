import WvpCpc.GBC.AdicQuadraticIndependence
import WvpCpc.GBC.AdicContinuity

namespace Cotorsion.GBC.InternalPadic.IndependentFamily
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {θ w : M} (W : IndependentFamily N θ w)
noncomputable section

theorem evaluate_neg (v : IntegralVector N θ) : evaluate N W.func (-v)= -evaluate N W.func v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evaluate_add,neg_add_cancel,evaluate_zero]

theorem evaluate_sub (v u : IntegralVector N θ) : evaluate N W.func (v-u)=evaluate N W.func v-evaluate N W.func u := by
  rw [sub_eq_add_neg,evaluate_add,W.evaluate_neg,sub_eq_add_neg]

theorem affine_unique {u v : IntegralVector N θ} {a b : Element N}
    (eq : integerHom N a+evaluate N W.func v=integerHom N b+evaluate N W.func u) : a=b ∧ v=u := by
  have val : evaluate N W.func (v-u)=integerHom N (b-a) := by
    rw [W.evaluate_sub,map_sub]; linear_combination eq
  obtain ⟨vu,ba⟩ := W.evaluate_eq_integer val
  exact ⟨(sub_eq_zero.mp ba).symm,sub_eq_zero.mp vu⟩

theorem integral_of_mul_mem (j : Point (r:=r) (θ:=θ)) (x : Pad N) {m n : N.Element}
    {a b : Element N} {v u : IntegralVector N θ}
    (xm : integerHom N (power N m)*x=integerHom N a+evaluate N W.func v)
    (yn : integerHom N (power N n)*(W.value j*x)=integerHom N b+evaluate N W.func u) :
    ∃ c : Element N, x=integerHom N c := by
  let pm := power N m
  let pn := power N n
  have sm (z : Element N) (t : IntegralVector N θ) :
      evaluate N W.func (integralScalar z • t)=integerHom N z*evaluate N W.func t := evaluate_smul N _ _ _
  have eq : W.value j*(integerHom N (pn*a)+evaluate N W.func (integralScalar pn • v))=
      integerHom N (pm*b)+evaluate N W.func (integralScalar pm • u) := by
    rw [sm,sm,map_mul,map_mul]
    change integerHom N pm*x=_ at xm
    change integerHom N pn*(W.value j*x)=_ at yn
    linear_combination -integerHom N pn*W.value j*xm + integerHom N pm*yn
  obtain ⟨v₀,_,_⟩ := W.mul_evaluate_eq j eq
  have vp := sm pn v
  rw [v₀,evaluate_zero] at vp
  apply integer_pure N (n+m) (pn*a) x
  rw [power_add,map_mul,map_mul]
  change integerHom N pn*integerHom N pm*x=integerHom N pn*integerHom N a
  linear_combination integerHom N pn*xm-vp

end
end Cotorsion.GBC.InternalPadic.IndependentFamily
