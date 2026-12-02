import WvpCpc.GBC.FreeModuleFunctor
import WvpCpc.GBC.AdicVectors
import WvpCpc.GBC.AdicIndependentFamily

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def scalarFields : Fields M := ![completion N,(0 : Pad N).1,addition N,h.compose (integerScalarMap N) (multiplication N)]

theorem scalarFields_smul (a : Element N) (x : Pad N) :
    h.bin (scalarFields N 3) a.1 x.1=(integerHom N a*x).1 := by
  change h.value (h.value (h.compose (integerScalarMap N) (multiplication N)) a.1) x.1=_
  rw [h.compose_value (integerScalarMap_function N) a.2,integerScalarMap_val]
  rfl

theorem scalarModule : RightModule h (InternalInteger.fields N) (scalarFields N) := by
  have sm := scalarFields_smul N
  refine ⟨(ring N).toAdditive,h.compose_function (integerScalarMap_function N) (multiplication_function N),?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (sm 1 ⟨x,hx⟩).trans (congrArg Subtype.val (by simp : integerHom N 1 * (⟨x,hx⟩ : Pad N)=⟨x,hx⟩))
  · intro a ha b hb x hx
    let A : Element N := ⟨a,ha⟩
    let B : Element N := ⟨b,hb⟩
    let X : Pad N := ⟨x,hx⟩
    exact (sm (B*A) X).trans ((congrArg Subtype.val (by simp [mul_left_comm,mul_comm,mul_assoc] :
      integerHom N (B*A)*X=integerHom N A*(integerHom N B*X))).trans ((sm A _).symm.trans (congrArg (h.bin (scalarFields N 3) a) (sm B X).symm)))
  · intro a ha x hx y hy
    let A : Element N := ⟨a,ha⟩
    let X : Pad N := ⟨x,hx⟩
    let Y : Pad N := ⟨y,hy⟩
    exact (sm A (X+Y)).trans ((congrArg Subtype.val (mul_add (integerHom N A) X Y)).trans (congrArg₂ (h.bin (scalarFields N 2)) (sm A X).symm (sm A Y).symm))
  · intro a ha
    exact (sm ⟨a,ha⟩ 0).trans (congrArg Subtype.val (mul_zero _))
  · intro a ha b hb x hx
    let A : Element N := ⟨a,ha⟩
    let B : Element N := ⟨b,hb⟩
    let X : Pad N := ⟨x,hx⟩
    exact (sm (A+B) X).trans ((congrArg Subtype.val (by simp [add_mul] : integerHom N (A+B)*X = integerHom N A*X+integerHom N B*X)).trans
      (congrArg₂ (h.bin (scalarFields N 2)) (sm A X).symm (sm B X).symm))
  · intro x hx
    exact (sm 0 ⟨x,hx⟩).trans (congrArg Subtype.val (by simp : integerHom N 0 * (⟨x,hx⟩ : Pad N)=0))

abbrev IntegralVector (I : M) := FreeModule.Vector (Coefficients.integer N) I

def evalCode (I w : M) := FreeModule.lift (Coefficients.integer N) I (scalarFields N) w

variable {I w : M}
theorem evalCode_linear (fw : IsFunction r I (completion N) w) :
    Linear h (carrier N) (FreeModule.fields (Coefficients.integer N) I) (scalarFields N) (evalCode N I w) :=
  (FreeModule.lift_spec (Coefficients.integer N) (scalarModule N) fw).1

def evaluate (fw : IsFunction r I (completion N) w) (v : IntegralVector N I) : Pad N :=
  ⟨_,h.value_mem (evalCode_linear N fw).func v.2⟩

theorem evaluate_basis (fw : IsFunction r I (completion N) w) (i : FreeModule.Point (r:=r) I) :
    (evaluate N fw (FreeModule.basisVector (Coefficients.integer N) i)).1 = h.value w i.1 :=
  (FreeModule.lift_spec (Coefficients.integer N) (scalarModule N) fw).2 _ i.2

theorem evaluate_add (fw : IsFunction r I (completion N) w) (v u : IntegralVector N I) :
    evaluate N fw (v+u)=evaluate N fw v+evaluate N fw u := Subtype.ext ((evalCode_linear N fw).map_add _ v.2 _ u.2)

def coefficientInteger (z : (Coefficients.integer N).Element) : Element N := ⟨z.1,z.2⟩

theorem evaluate_smul (fw : IsFunction r I (completion N) w) (a : (Coefficients.integer N).Element) (v : IntegralVector N I) :
    evaluate N fw (a • v)=integerHom N (coefficientInteger N a)*evaluate N fw v :=
  Subtype.ext (((evalCode_linear N fw).map_smul _ a.2 _ v.2).trans (scalarFields_smul N (coefficientInteger N a) (evaluate N fw v)))

theorem evaluate_zero (fw : IsFunction r I (completion N) w) : evaluate N fw 0=0 :=
  Subtype.ext ((evalCode_linear N fw).map_zero h (FreeModule.module (Coefficients.integer N) I) (scalarModule N))

theorem evaluate_mem_adjoin (fw : IsFunction r I (completion N) w) {S : M} (sub : SubsetOf r S (completion N))
    (v : IntegralVector N I) (mem : ∀ i : FreeModule.Point (r:=r) I, FreeModule.coeff (Coefficients.integer N) v i ≠ 0 → r (h.value w i.1) (adjoin N S)) :
    r (evaluate N fw v).1 (adjoin N S) := by
  let Z := Coefficients.integer N
  let A := adjoin N S
  let f := evalCode N I w
  have L := evalCode_linear N fw
  have c := ((h.classMap_const f).apply h h.classMap_id).membership h (h.classMap_const A)
  obtain ⟨T,mT⟩ := h.separation _ c (FreeModule.coefficients Z I)
  have m (x : M) : r x T ↔ r x (FreeModule.coefficients Z I) ∧ r (h.value f x) A := mT x
  have cl : InternalModule.Closed (h:=h) T Z.fields (FreeModule.fields Z I) := by
    refine ⟨fun x hx => ((m x).1 hx).1,(m _).2 ⟨(0 : IntegralVector N I).2,?_⟩,?_,?_⟩
    · change r (evaluate N fw 0).1 A
      rw [evaluate_zero]
      simpa only [map_zero] using integer_mem_adjoin N sub 0
    · intro x hx y hy
      obtain ⟨xc,xa⟩ := (m x).1 hx
      obtain ⟨yc,ya⟩ := (m y).1 hy
      let X : IntegralVector N I := ⟨x,xc⟩
      let Y : IntegralVector N I := ⟨y,yc⟩
      refine (m _).2 ⟨(X+Y).2,?_⟩
      change r (evaluate N fw (X+Y)).1 A
      rw [evaluate_add]
      exact (add_mul_mem_adjoin N sub xa ya).1
    · intro a ha x hx
      obtain ⟨xc,xa⟩ := (m x).1 hx
      let X : IntegralVector N I := ⟨x,xc⟩
      let b : Z.Element := ⟨a,ha⟩
      refine (m _).2 ⟨(b • X).2,?_⟩
      change r (evaluate N fw (b • X)).1 A
      rw [evaluate_smul]
      exact (add_mul_mem_adjoin N sub (integer_mem_adjoin N sub _) xa).2
  apply ((m _).1 (FreeModule.mem_of_basis Z cl v ?_)).2
  intro i nz
  refine (m _).2 ⟨(FreeModule.basisVector Z i).2,?_⟩
  change r (evaluate N fw (FreeModule.basisVector (Coefficients.integer N) i)).1 (adjoin N S)
  rw [evaluate_basis]
  exact mem i nz

end
end Cotorsion.GBC.InternalPadic
