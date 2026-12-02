import WvpCpc.GBC.ComplexScalarAction
import WvpCpc.GBC.ComplexEncodedMaps
import WvpCpc.Triangular.Equivalence

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory MulOpposite CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
namespace Pieces
variable (A : RingAxioms h R) {X : Fields M} (B : RightModule h (TriangularRing.fields (h:=h) R) X)
abbrev Q := Triangular.moduleComplex ((triangularPresentation A).bundle B)
def term (i : Fin 3) : ModuleCat A.Elementsᵐᵒᵖ := ![(Q A B).X₁,(Q A B).X₂,(Q A B).X₃] i
def unitMatrix (i : Fin 3) : Triangular A.Elements := ![Triangular.e₀₀,Triangular.e₁₁,Triangular.e₂₂] i
def idempotent (i : Fin 3) := (triangularPresentation A).val (unitMatrix A i)
def carrier (X : Fields M) (i : Fin 3) := equalizerCarrier h (X 0) (h.value (X 3) (idempotent A i)) (h.identity (X 0))
theorem mem_carrier {i : Fin 3} {x : M} : r x (carrier A X i) ↔ r x (X 0) ∧ h.bin (X 3) (idempotent A i) x=x := by
  rw [carrier,mem_equalizer h]
  exact and_congr_right (fun m=> by rw [h.identity_value m]; rfl)

def diagCode (R : RingFields M) (s : M) := h.tupleCode ![s,s,s,R 1,R 1]
theorem diagCode_class (R : RingFields M) : h.ClassMap (diagCode (h:=h) R) := by
  apply h.classMap_tupleCode
  intro i
  fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _
theorem diagCode_eq (s : A.Elements) : diagCode (h:=h) R s.1=(triangularPresentation A).val (Triangular.diag s) := by
  exact congrArg h.tupleCode (funext fun i => by fin_cases i <;> rfl)

def scalar (X : Fields M) (i : Fin 3) := operation (R 0) (carrier A X i) (((h.classMap_const (X 3)).apply h (h.classMap_first.comp h (diagCode_class R))).apply h h.classMap_second)
def fields (X : Fields M) (i : Fin 3) : Fields M := ![carrier A X i,X 1,h.restrictBin (X 2) (carrier A X i) (carrier A X i),scalar A X i]
theorem scale_value {i : Fin 3} {s x : M} (ms : r s (R 0)) (mx : r x (carrier A X i)) : h.bin (fields A X i 3) s x=h.bin (X 3) (diagCode (h:=h) R s) x := by
  simpa only [Function.comp_apply,h.first_pair,h.second_pair] using operation_value (((h.classMap_const (X 3)).apply h (h.classMap_first.comp h (diagCode_class R))).apply h h.classMap_second) ms mx

def pointEquiv (i : Fin 3) : term A B i ≃ {x : (triangularPresentation A).bundle B // op (unitMatrix A i) • x=x} :=
  Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (Fin.cases (Equiv.refl _) (fun i => i.elim0))) i

def val (i : Fin 3) (x : term A B i) : M := (pointEquiv A B i x).1.1

theorem val_mem {i : Fin 3} (x : term A B i) : r (val A B i x) (carrier A X i) :=
  (mem_carrier A).2 ⟨(pointEquiv A B i x).1.2,congrArg Subtype.val (pointEquiv A B i x).2⟩

def presentation (i : Fin 3) : PointPresentation (ringPresentation A) (fields A X i) (term A B i) where
  val := val A B i
  inj _ _ e := (pointEquiv A B i).injective (Subtype.ext (Subtype.ext e))
  members x := by
    constructor
    · intro mx
      obtain ⟨m,eq⟩ := (mem_carrier A).1 mx
      let v : {y : (triangularPresentation A).bundle B // op (unitMatrix A i) • y=y} := ⟨⟨x,m⟩,Subtype.ext eq⟩
      exact ⟨(pointEquiv A B i).symm v,congrArg (fun t => t.1.1) ((pointEquiv A B i).apply_symm_apply v).symm⟩
    · rintro ⟨v,rfl⟩
      exact val_mem A B v
  zero := by fin_cases i <;> rfl
  add x y := by
    apply (h.restrictBin_value (X 2) (val_mem A B x) (val_mem A B y)).trans
    fin_cases i <;> rfl
  smul s x := by
    apply (scale_value A s.2 (val_mem A B x)).trans
    rw [diagCode_eq A s]
    fin_cases i <;> rfl

include B in
theorem module (i : Fin 3) : RightModule h R (fields A X i) := by
  let C := presentation A B i
  apply C.module
  · apply h.restrictBin_function
    intro x mx y my
    obtain ⟨a,rfl⟩ := (C.members x).1 mx
    obtain ⟨b,rfl⟩ := (C.members y).1 my
    exact ((h.restrictBin_value (X 2) mx my).symm.trans (C.add a b)).symm ▸ C.mem _
  · apply C.operation_function (((h.classMap_const (X 3)).apply h (h.classMap_first.comp h (diagCode_class R))).apply h h.classMap_second)
    intro s ms x mx
    obtain ⟨a,rfl⟩ := ((ringPresentation A).members s).1 ms
    obtain ⟨v,rfl⟩ := (C.members x).1 mx
    exact ⟨op a • v,C.smul a v⟩

end Pieces
end
end Cotorsion.GBC.InternalModule.Complex
