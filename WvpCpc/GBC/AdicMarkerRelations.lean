import WvpCpc.GBC.AdicCoefficientRelations

namespace Cotorsion.GBC.InternalPadic.IndependentFamily
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {I θ w : M} (W : IndependentFamily N θ w)
noncomputable section

def marker (j k : Point (r:=r) (θ:=θ)) (x y : IntegralVector N I) : Vector N I :=
  scale N (W.value j) (integral N x)+scale N (W.value k) (integral N y)

def pairRow (j k : Point (r:=r) (θ:=θ)) (a b : (Coefficients.integer N).Element) : IntegralVector N θ :=
  a • FreeModule.basisVector (Coefficients.integer N) j + b • FreeModule.basisVector (Coefficients.integer N) k

theorem evaluate_pairRow (j k : Point (r:=r) (θ:=θ)) (a b : (Coefficients.integer N).Element) :
    evaluate N W.func (pairRow j k a b) = W.value j*integerHom N (coefficientInteger N a)+W.value k*integerHom N (coefficientInteger N b) := by
  have ev (t : Point (r:=r) (θ:=θ)) : evaluate N W.func (FreeModule.basisVector (Coefficients.integer N) t)=W.value t := Subtype.ext (evaluate_basis N W.func t)
  rw [pairRow,evaluate_add,evaluate_smul,evaluate_smul,ev,ev]
  ring

theorem marker_coordinate (j k : Point (r:=r) (θ:=θ)) (x y : IntegralVector N I) (i : Point (r:=r) (θ:=I)) :
    coordinate N (W.marker j k x y) i=evaluate N W.func (pairRow j k (coeff x i) (coeff y i)) := by
  rw [marker,coord_add,coord_scale,coord_scale,coord_integral,coord_integral,W.evaluate_pairRow]

open Classical in
theorem pairRow_coeff (j k t : Point (r:=r) (θ:=θ)) (a b : (Coefficients.integer N).Element) :
    coeff (pairRow j k a b) t=(if j=t then a else 0)+(if k=t then b else 0) := by
  simp only [pairRow,coeff,FreeModule.coeff_add,FreeModule.coeff_smul,FreeModule.coeff_basis]
  by_cases et : j=t <;> by_cases ek : k=t <;> simp [et,ek]

theorem relation_integral (j k : Point (r:=r) (θ:=θ)) (L : Operator N I) (x : IntegralVector N I) :
    W.CoefficientRelation j k L (integral N x) := by
  refine ⟨0,fun i => ⟨coefficientInteger N (coeff x i),0,?_,?_,?_⟩⟩
  · rw [evaluate_zero,add_zero,coord_integral]
  · simp only [coeff,FreeModule.coeff_zero]
  · simp only [coeff,map_zero,FreeModule.coeff_zero]

theorem relation_marker (j k : Point (r:=r) (θ:=θ)) (jk : j≠k) (L : Operator N I) (x : IntegralVector N I) :
    W.CoefficientRelation j k L (W.marker j k x (L x)) := by
  refine ⟨x,fun i => ⟨0,pairRow j k (coeff x i) (coeff (L x) i),?_,?_,?_⟩⟩
  · rw [map_zero,zero_add,W.marker_coordinate]
  · simp [pairRow_coeff,jk,Ne.symm jk]
  · simp [pairRow_coeff,jk,Ne.symm jk]

theorem relation_other_marker {j k l t : Point (r:=r) (θ:=θ)} (lj : l≠j) (lk : l≠k) (tj : t≠j) (tk : t≠k)
    (L : Operator N I) (x y : IntegralVector N I) : W.CoefficientRelation j k L (W.marker l t x y) := by
  refine ⟨0,fun i => ⟨0,pairRow l t (coeff x i) (coeff y i),?_,?_,?_⟩⟩
  · rw [map_zero,zero_add,W.marker_coordinate]
  · simp only [pairRow_coeff,if_neg lj,if_neg tj,zero_add,coeff,FreeModule.coeff_zero]
  · simp only [pairRow_coeff,if_neg lk,if_neg tk,zero_add,coeff,map_zero,FreeModule.coeff_zero]

theorem eq_of_relation_marker (j k : Point (r:=r) (θ:=θ)) (jk : j≠k) {L : Operator N I} {x y : IntegralVector N I} (n : N.Element)
    (mem : W.CoefficientRelation j k L (scale N (integerHom N (power N n)) (W.marker j k x y))) : y=L x := by
  classical
  let p := integralScalar (power N n)
  obtain ⟨c,hc⟩ := mem
  have cols (i : Point (r:=r) (θ:=I)) : coeff (p • x) i=coeff c i ∧ coeff (p • y) i=coeff (L c) i := by
    obtain ⟨a,v,e,vj,vk⟩ := hc i
    let row := pairRow j k (coeff x i) (coeff y i)
    have er : integerHom N 0+evaluate N W.func (p • row)=integerHom N a+evaluate N W.func v := by
      rw [map_zero,zero_add,evaluate_smul]
      rw [coord_scale,W.marker_coordinate] at e
      exact e
    have same := (W.affine_unique er).2
    have col (t : Point (r:=r) (θ:=θ)) := congrArg (coeff · t) same
    constructor
    · have e := (col j).trans vj
      simpa only [coeff,row,FreeModule.coeff_smul,pairRow_coeff,if_pos rfl,if_neg (Ne.symm jk),add_zero] using e
    · have e := (col k).trans vk
      simpa only [coeff,row,FreeModule.coeff_smul,pairRow_coeff,if_neg jk,if_pos rfl,zero_add] using e
  have vx : p • x=c := FreeModule.ext _ _ _ (fun i => (cols i).1)
  have vy : p • y=L c := FreeModule.ext _ _ _ (fun i => (cols i).2)
  rw [← vx,map_smul] at vy
  apply FreeModule.ext _ _ _
  intro i
  have e := congrArg (coeff · i) vy
  simp only [coeff,FreeModule.coeff_smul] at e
  have dom : ∀ a b : (Coefficients.integer N).Element, p*a=p*b → a=b := by
    intro a b eq
    apply Subtype.ext
    have e' : power N n*coefficientInteger N a=power N n*coefficientInteger N b := Subtype.ext (congrArg Subtype.val eq)
    exact congrArg Subtype.val (show coefficientInteger N a = coefficientInteger N b from mul_left_cancel₀ (power_ne_zero N n) e')
  exact dom _ _ e

end
end Cotorsion.GBC.InternalPadic.IndependentFamily
