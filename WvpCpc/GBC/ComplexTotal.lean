import WvpCpc.GBC.ComplexRepresentation
import WvpCpc.GBC.ComplexPoints

namespace Cotorsion.GBC.InternalModule.Complex
open MulOpposite CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} (K : Complex h R)
def carrier := h.tupleSet (fun i : Fin 3 => K.term i 0)
def addTuple (p : M) := h.tupleCode (fun i : Fin 3 => h.bin (K.term i 2) (h.tupleEntry i (h.first p)) (h.tupleEntry i (h.second p)))
theorem addTuple_class : h.ClassMap K.addTuple :=
  h.classMap_tupleCode (fun i => ((h.classMap_const (K.term i 2)).apply h (h.classMap_first.comp h (h.classMap_tupleEntry i))).apply h (h.classMap_second.comp h (h.classMap_tupleEntry i)))
private def matCoord (i : Fin 5) (p : M) := h.tupleEntry i (h.first p)
private def vecCoord (i : Fin 3) (p : M) := h.tupleEntry i (h.second p)
def scaleTuple (p : M) := h.tupleCode ![
  h.bin (K.X₁ 3) (matCoord (h:=h) 0 p) (vecCoord (h:=h) 0 p),
  h.bin (K.X₂ 2) (h.bin (K.X₂ 3) (matCoord (h:=h) 3 p) (h.value K.f (vecCoord (h:=h) 0 p))) (h.bin (K.X₂ 3) (matCoord (h:=h) 1 p) (vecCoord (h:=h) 1 p)),
  h.bin (K.X₃ 2) (h.bin (K.X₃ 3) (matCoord (h:=h) 4 p) (h.value K.g (vecCoord (h:=h) 1 p))) (h.bin (K.X₃ 3) (matCoord (h:=h) 2 p) (vecCoord (h:=h) 2 p))]
theorem scaleTuple_class : h.ClassMap K.scaleTuple := by
  let s (i : Fin 5) : h.ClassMap (matCoord (h:=h) i) := h.classMap_first.comp h (h.classMap_tupleEntry i)
  let v (i : Fin 3) : h.ClassMap (vecCoord (h:=h) i) := h.classMap_second.comp h (h.classMap_tupleEntry i)
  apply h.classMap_tupleCode
  intro i
  fin_cases i
  · exact ((h.classMap_const (K.X₁ 3)).apply h (s 0)).apply h (v 0)
  · exact ((h.classMap_const (K.X₂ 2)).apply h (((h.classMap_const (K.X₂ 3)).apply h (s 3)).apply h ((h.classMap_const K.f).apply h (v 0)))).apply h (((h.classMap_const (K.X₂ 3)).apply h (s 1)).apply h (v 1))
  · exact ((h.classMap_const (K.X₃ 2)).apply h (((h.classMap_const (K.X₃ 3)).apply h (s 4)).apply h ((h.classMap_const K.g).apply h (v 1)))).apply h (((h.classMap_const (K.X₃ 3)).apply h (s 2)).apply h (v 2))

def total : Fields M := ![K.carrier,h.tupleCode (fun i : Fin 3 => K.term i 1),operation K.carrier K.carrier K.addTuple_class,operation (TriangularRing.carrier (h:=h) R) K.carrier K.scaleTuple_class]

variable (A : RingAxioms h R)
def encodeTuple (x : Triangular.Total (K.points A)) := h.tupleCode ![x.1.1,x.2.1.1,x.2.2.1]

theorem mem_total (x : M) : r x K.carrier ↔ ∃ t : Triangular.Total (K.points A), x=K.encodeTuple A t := by
  rw [carrier,h.mem_tupleSet]
  constructor
  · rintro ⟨t,m,rfl⟩
    refine ⟨(⟨t 0,m 0⟩,⟨t 1,m 1⟩,⟨t 2,m 2⟩),congrArg h.tupleCode (funext fun i => ?_)⟩
    fin_cases i <;> rfl
  · rintro ⟨t,rfl⟩
    refine ⟨_,?_,rfl⟩
    intro i
    fin_cases i
    · exact t.1.2
    · exact t.2.1.2
    · exact t.2.2.2

def presentation : PointPresentation (triangularPresentation A) K.total (Triangular.Total (K.points A)) where
  val := K.encodeTuple A
  inj {x y} eq := by
    have e (i : Fin 3) := congrArg (h.tupleEntry i) eq
    simp only [encodeTuple,h.tupleEntry_code] at e
    exact Prod.ext (Subtype.ext (e 0)) (Prod.ext (Subtype.ext (e 1)) (Subtype.ext (e 2)))
  members := K.mem_total A
  zero := congrArg h.tupleCode (funext (fun i : Fin 3 => by fin_cases i <;> rfl))
  add x y := by
    have m (v : Triangular.Total (K.points A)) := (K.mem_total A _).2 ⟨v,rfl⟩
    apply (operation_value K.addTuple_class (m x) (m y)).trans
    apply congrArg h.tupleCode
    funext i
    simp only [addTuple,encodeTuple,h.tupleEntry_code,h.first_pair,h.second_pair]
    fin_cases i <;> rfl
  smul a x := by
    have ma := (TriangularRing.mem_carrier A).2 ⟨a,rfl⟩
    have mx := (K.mem_total A _).2 ⟨x,rfl⟩
    apply (operation_value K.scaleTuple_class ma mx).trans
    apply congrArg h.tupleCode
    funext i
    simp only [scaleTuple,matCoord,vecCoord,encodeTuple,TriangularRing.encode,h.tupleEntry_code,h.first_pair,h.second_pair,Function.comp_apply]
    fin_cases i <;> rfl

include A in
theorem total_module : RightModule h (TriangularRing.fields (h:=h) R) K.total := by
  let C := K.presentation A
  apply C.module
  · apply C.operation_function K.addTuple_class
    intro x mx y my
    obtain ⟨a,rfl⟩ := (K.mem_total A _).1 mx
    obtain ⟨b,rfl⟩ := (K.mem_total A _).1 my
    exact ⟨a+b,C.add a b⟩
  · apply C.operation_function K.scaleTuple_class
    intro x mx y my
    obtain ⟨a,rfl⟩ := (TriangularRing.mem_carrier A).1 mx
    obtain ⟨b,rfl⟩ := (K.mem_total A _).1 my
    exact ⟨op a • b,C.smul a b⟩

end
end Cotorsion.GBC.InternalModule.Complex
