import WvpCpc.GBC.AdicIntegralCriterion
import WvpCpc.GBC.AdicIntegralVectors

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {I θ w : M}
namespace IndependentFamily
variable (W : IndependentFamily N θ w)
noncomputable section

abbrev Operator (N : NaturalNumbers h) (I : M) := FreeModule.Map (Coefficients.integer N) I I

def CoefficientRelation (j k : Point (r:=r) (θ:=θ)) (L : Operator N I) (x : Vector N I) : Prop :=
  ∃ c : IntegralVector N I, ∀ i : Point (r:=r) (θ:=I), ∃ a : Element N, ∃ v : IntegralVector N θ,
    coordinate N x i = integerHom N a + evaluate N W.func v ∧ coeff v j = coeff c i ∧ coeff v k = coeff (L c) i

private theorem relation_set (j k : Point (r:=r) (θ:=θ)) (L : Operator N I) (cL : FreeModule.Coded (Coefficients.integer N) L) :
    ∃ S, (SubsetOf r S (vectorFields N I 0)) ∧ ∀ x : Vector N I, r x.1 S ↔ W.CoefficientRelation j k L x := by
  obtain ⟨l,_,el⟩ := cL
  let η := Expr.var (A:=ℕ)
  let at' (a b : ℕ) : Expr ℕ := .app (η a) (η b)
  let φ : SetFormula 0 := .exIn 12 (η 1) (.allIn 13 (η 2) (.exIn 14 (η 3) (.exIn 15 (η 4)
    (.conj (.eq (at' 0 13) (.app (.app (η 5) (at' 6 14)) (at' 7 15)))
    (.conj (.eq (at' 15 8) (at' 12 13)) (.eq (at' 15 9) (.app (at' 10 12) (η 13))))))))
  let F : Fin 11 → M → M := ![id,fun _=>FreeModule.coefficients (Coefficients.integer N) I,fun _=>I,fun _=>carrier N,
    fun _=>FreeModule.coefficients (Coefficients.integer N) θ,fun _=>addition N,fun _=>integerScalarMap N,
    fun _=>evalCode N θ w,fun _=>j.1,fun _=>k.1,fun _=>l]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i=>i.elim0) F (fun i=>by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  obtain ⟨S,m⟩ := h.separation _ c (vectorFields N I 0)
  refine ⟨S,fun x hx => ((m x).1 hx).1,fun x=>?_⟩
  rw [m,and_iff_right (show r x.1 (vectorFields N I 0) from x.2)]
  simp only [φ,SetFormula.exIn,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,η,at',F,Set.mem_setOf_eq,id_eq]
  constructor
  · rintro ⟨d,hd,ok⟩
    let D : IntegralVector N I := ⟨d,hd⟩
    refine ⟨D,fun i=>?_⟩
    obtain ⟨a,ha,v,hv,eq,e₀,e₁⟩ := ok i.1 i.2
    let A : Element N := ⟨a,ha⟩
    refine ⟨A,⟨v,hv⟩,Subtype.ext ?_,Subtype.ext e₀,Subtype.ext ?_⟩
    exact eq.trans (congrArg (fun y=>h.bin (addition N) y (h.value (evalCode N θ w) v)) (integerScalarMap_val N A))
    exact e₁.trans (congrArg (h.value · i.1) (el D))
  · rintro ⟨D,ok⟩
    refine ⟨D.1,D.2,fun i hi=>?_⟩
    obtain ⟨a,v,eq,e₀,e₁⟩ := ok ⟨i,hi⟩
    refine ⟨a.1,a.2,v.1,v.2,?_,congrArg Subtype.val e₀,?_⟩
    exact (congrArg Subtype.val eq).trans (congrArg (fun y=>h.bin (addition N) y (h.value (evalCode N θ w) v.1)) (integerScalarMap_val N a).symm)
    exact (congrArg Subtype.val e₁).trans (congrArg (h.value · i) (el D).symm)

def relationCarrier (j k : Point (r:=r) (θ:=θ)) {L : Operator N I} (cL : FreeModule.Coded (Coefficients.integer N) L) := (W.relation_set j k L cL).choose

theorem mem_relationCarrier (j k : Point (r:=r) (θ:=θ)) {L : Operator N I} (cL : FreeModule.Coded (Coefficients.integer N) L) (x : Vector N I) :
    r x.1 (W.relationCarrier j k cL) ↔ W.CoefficientRelation j k L x := (W.relation_set j k L cL).choose_spec.2 x

theorem relationCarrier_closed (j k : Point (r:=r) (θ:=θ)) {L : Operator N I} (cL : FreeModule.Coded (Coefficients.integer N) L) :
    Closed N (I:=I) (W.relationCarrier j k cL) := by
  have sub := (W.relation_set j k L cL).choose_spec.1
  have m := W.mem_relationCarrier j k cL
  refine ⟨sub,(m 0).2 ⟨0,fun i=>⟨0,0,?_,?_,?_⟩⟩,?_,?_⟩
  · simp [evaluate_zero]
  · rw [coeff,coeff,FreeModule.coeff_zero,FreeModule.coeff_zero]
  · rw [map_zero,coeff,coeff,FreeModule.coeff_zero,FreeModule.coeff_zero]
  · intro x hx y hy
    let X : Vector N I := ⟨x,sub x hx⟩
    let Y : Vector N I := ⟨y,sub y hy⟩
    obtain ⟨c,hc⟩ := (m X).1 hx
    obtain ⟨d,hd⟩ := (m Y).1 hy
    apply (m (X+Y)).2
    refine ⟨c+d,fun i=>?_⟩
    obtain ⟨a,v,ev,vj,vk⟩ := hc i
    obtain ⟨b,u,eu,uj,uk⟩ := hd i
    refine ⟨a+b,v+u,?_,?_,?_⟩
    · rw [coord_add,ev,eu,map_add,evaluate_add]; abel
    · simp only [coeff,FreeModule.coeff_add]; exact congrArg₂ (· + ·) vj uj
    · simp only [coeff,FreeModule.coeff_add,map_add]; exact congrArg₂ (· + ·) vk uk
  · intro a ha x hx
    let X : Vector N I := ⟨x,sub x hx⟩
    let A : Element N := ⟨a,ha⟩
    obtain ⟨c,hc⟩ := (m X).1 hx
    rw [vectorFields_smul N A X]
    apply (m (scale N (integerHom N A) X)).2
    refine ⟨integralScalar A • c,fun i => ?_⟩
    obtain ⟨b,v,ev,vj,vk⟩ := hc i
    refine ⟨A*b,integralScalar A • v,?_,?_,?_⟩
    · rw [coord_scale,ev,map_mul,evaluate_smul,_root_.mul_add]; rfl
    · simp only [coeff,FreeModule.coeff_smul]; exact congrArg (integralScalar A * ·) vj
    · simp only [coeff,map_smul,FreeModule.coeff_smul]; exact congrArg (integralScalar A * ·) vk

end
end IndependentFamily
end Cotorsion.GBC.InternalPadic
