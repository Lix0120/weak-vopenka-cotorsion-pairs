import WvpCpc.GBC.TriangularRing
import WvpCpc.Triangular.Complex

namespace Cotorsion.GBC.InternalModule.Complex
open MulOpposite
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

structure ScalarPresentation (h : Model r classes) (R : RingFields M) (S : Type v) [Ring S] where
  val : S → M
  members : ∀ s, r s (R 0) ↔ ∃ a, s=val a
  zero : R 1=val 0
  one : R 2=val 1
  add : ∀ a b, h.bin (R 3) (val a) (val b)=val (a+b)
  mul : ∀ a b, h.bin (R 4) (val a) (val b)=val (a*b)

def ringPresentation {R : RingFields M} (A : RingAxioms h R) : ScalarPresentation h R A.Elements where
  val := Subtype.val
  members x := ⟨fun mx => ⟨⟨x,mx⟩,rfl⟩,fun ⟨a,e⟩ => e ▸ a.2⟩
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl

def triangularPresentation {R : RingFields M} (A : RingAxioms h R) : ScalarPresentation h (TriangularRing.fields (h:=h) R) (Triangular A.Elements) where
  val := TriangularRing.encode (h:=h) Subtype.val
  members _ := TriangularRing.mem_carrier A
  zero := TriangularRing.zero_eq A
  one := TriangularRing.one_eq A
  add := TriangularRing.encode_add A
  mul := TriangularRing.encode_mul A

variable {R : RingFields M} {S : Type v} [Ring S]
structure PointPresentation (P : ScalarPresentation h R S) (X : Fields M) (V : Type w) [AddCommGroup V] [Module Sᵐᵒᵖ V] where
  val : V → M
  inj : Function.Injective val
  members : ∀ x, r x (X 0) ↔ ∃ a, x=val a
  zero : X 1=val 0
  add : ∀ a b, h.bin (X 2) (val a) (val b)=val (a+b)
  smul : ∀ a x, h.bin (X 3) (P.val a) (val x)=val (op a • x)

namespace PointPresentation
variable {P : ScalarPresentation h R S} {X : Fields M} {V : Type w} [AddCommGroup V] [Module Sᵐᵒᵖ V] (C : PointPresentation P X V)

theorem mem (x : V) : r (C.val x) (X 0) := (C.members _).2 ⟨x,rfl⟩

include C in
theorem module (fa : IsFunction r (X 0) (h.functions (X 0) (X 0)) (X 2)) (fs : IsFunction r (R 0) (h.functions (X 0) (X 0)) (X 3)) : RightModule h R X := by
  have xm {Q : M → Prop} (p : ∀ a, Q (C.val a)) (x : M) (mx : r x (X 0)) : Q x := ((C.members x).1 mx).elim fun a e => e ▸ p a
  have sm {Q : M → Prop} (p : ∀ a, Q (P.val a)) (x : M) (mx : r x (R 0)) : Q x := ((P.members x).1 mx).elim fun a e => e ▸ p a
  refine ⟨⟨C.zero ▸ C.mem 0,fa,?_,?_,?_,?_⟩,fs,?_,?_,?_,?_,?_,?_⟩
  · exact xm (fun a => xm (fun b => xm (fun t => by simp only [C.add,add_assoc])))
  · exact xm (fun a => by simp only [C.zero,C.add,zero_add])
  · exact xm (fun a => ⟨C.val (-a),C.mem _,(C.add (-a) a).trans ((congrArg C.val (neg_add_cancel a)).trans C.zero.symm)⟩)
  · exact xm (fun a => xm (fun b => by simp only [C.add,add_comm]))
  · exact xm (fun x => by simp only [P.one,C.smul,op_one,one_smul])
  · exact sm (fun a => sm (fun b => xm (fun x => by simp only [P.mul,C.smul,op_mul,mul_smul])))
  · exact sm (fun a => xm (fun x => xm (fun y => by simp only [C.add,C.smul,smul_add])))
  · exact sm (fun a => by simp only [C.zero,C.smul,smul_zero])
  · exact sm (fun a => sm (fun b => xm (fun x => by simp only [P.add,C.smul,C.add,op_add,add_smul])))
  · exact xm (fun x => by simp only [P.zero,C.smul,op_zero,zero_smul,C.zero])

theorem operation_function {U W : M} {f : M → M} (c : h.ClassMap f) (e : ∀ x, r x U → ∀ y, r y W → ∃ v, h.bin (CoherentEnd.operation U W c) x y=C.val v) :
    IsFunction r U (h.functions W (X 0)) (CoherentEnd.operation U W c) := by
  apply CoherentEnd.operation_func
  intro x mx y my
  obtain ⟨v,eq⟩ := e x mx y my
  exact ((CoherentEnd.operation_value c mx my).symm.trans eq).symm ▸ C.mem v

end PointPresentation
end
end Cotorsion.GBC.InternalModule.Complex
