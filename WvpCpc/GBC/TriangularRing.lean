import WvpCpc.Triangular.Quotient
import WvpCpc.GBC.RelationTuples
import WvpCpc.GBC.AbelianNaturalAction
import WvpCpc.GBC.CoherentEndFunctions

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def RingAxioms.Elements {R : RingFields M} (A : RingAxioms h R) := A.toAdditive.Element

/-- The ring on the elements of any material ring R. -/
instance RingAxioms.elements {R : RingFields M} (A : RingAxioms h R) : Ring A.Elements := by
  letI : One A.toAdditive.Element := ⟨⟨_,A.one_mem⟩⟩
  letI : Mul A.toAdditive.Element := ⟨fun x y => ⟨_,h.bin_mem A.mul_func x.2 y.2⟩⟩
  change Ring A.toAdditive.Element
  exact Ring.ofMinimalAxioms add_assoc zero_add neg_add_cancel (fun x y z => Subtype.ext (A.mul_assoc _ x.2 _ y.2 _ z.2))
    (fun x => Subtype.ext (A.one_mul _ x.2)) (fun x => Subtype.ext (A.mul_one _ x.2))
    (fun x y z => Subtype.ext (A.left_distrib _ x.2 _ y.2 _ z.2))
    (fun x y z => Subtype.ext (A.right_distrib _ x.2 _ y.2 _ z.2))

namespace TriangularRing
open CoherentEnd
variable (R : RingFields M)

def carrier := h.tupleSet (fun _ : Fin 5 => R 0)

/-- The five coordinates (00,11,22,01,12), in the order of the matrix presentation. -/
def entries {A : Type*} (x : Triangular A) : Fin 5 → A := ![x.r00,x.r11,x.r22,x.r01,x.r12]

def encode {A : Type*} (v : A → M) (x : Triangular A) := h.tupleCode (v ∘ entries x)

private def sum (p : M) (i : Fin 5) := h.bin (R 3) (h.tupleEntry i (h.first p)) (h.tupleEntry i (h.second p))
private def productEntry (p : M) (i j : Fin 5) := h.bin (R 4) (h.tupleEntry i (h.first p)) (h.tupleEntry j (h.second p))
private def product (p : M) : Fin 5 → M :=
  ![productEntry (h:=h) R p 0 0,productEntry (h:=h) R p 1 1,productEntry (h:=h) R p 2 2,
    h.bin (R 3) (productEntry (h:=h) R p 0 3) (productEntry (h:=h) R p 3 1),
    h.bin (R 3) (productEntry (h:=h) R p 1 4) (productEntry (h:=h) R p 4 2)]

private theorem sum_class : h.ClassMap (fun p => h.tupleCode (sum (h:=h) R p)) :=
  h.classMap_tupleCode (fun i => ((h.classMap_const (R 3)).apply h
    (h.classMap_first.comp h (h.classMap_tupleEntry i))).apply h (h.classMap_second.comp h (h.classMap_tupleEntry i)))

private theorem product_class : h.ClassMap (fun p => h.tupleCode (product (h:=h) R p)) := by
  have c (i j : Fin 5) : h.ClassMap (fun p => productEntry (h:=h) R p i j) := ((h.classMap_const (R 4)).apply h
    (h.classMap_first.comp h (h.classMap_tupleEntry i))).apply h (h.classMap_second.comp h (h.classMap_tupleEntry j))
  apply h.classMap_tupleCode
  intro i
  fin_cases i
  · exact c 0 0
  · exact c 1 1
  · exact c 2 2
  · exact ((h.classMap_const (R 3)).apply h (c 0 3)).apply h (c 3 1)
  · exact ((h.classMap_const (R 3)).apply h (c 1 4)).apply h (c 4 2)

def add := operation (carrier (h:=h) R) (carrier (h:=h) R) (sum_class (h:=h) R)
def mul := operation (carrier (h:=h) R) (carrier (h:=h) R) (product_class (h:=h) R)
def fields : RingFields M :=
  ![carrier (h:=h) R,h.tupleCode (fun _ : Fin 5 => R 1),h.tupleCode ![R 2,R 2,R 2,R 1,R 1],add (h:=h) R,mul (h:=h) R]

variable {R} (A : RingAxioms h R)
local notation "Point" => A.Elements
local notation "T" => Triangular Point
local notation "ofMatrix" => encode (h:=h) (Subtype.val : Point → M)

theorem mem_carrier {x : M} : r x (carrier (h:=h) R) ↔ ∃ a : T, x=ofMatrix a := by
  rw [carrier,h.mem_tupleSet]
  constructor
  · rintro ⟨t,m,rfl⟩
    let v (i : Fin 5) : Point := ⟨t i,m i⟩
    refine ⟨⟨v 0,v 1,v 2,v 3,v 4⟩,congrArg h.tupleCode (funext fun i => ?_)⟩
    fin_cases i <;> rfl
  · rintro ⟨a,rfl⟩
    exact ⟨_,fun i => (entries a i).2,rfl⟩

theorem encode_add (x y : T) : h.bin (add (h:=h) R) (ofMatrix x) (ofMatrix y)=ofMatrix (x+y) := by
  have mem (t : T) := (mem_carrier A).2 ⟨t,rfl⟩
  apply (operation_value (sum_class (h:=h) R) (mem x) (mem y)).trans
  apply congrArg h.tupleCode
  funext i
  simp only [sum,encode,h.first_pair,h.second_pair,h.tupleEntry_code,Function.comp_apply]
  fin_cases i <;> rfl

theorem encode_mul (x y : T) : h.bin (mul (h:=h) R) (ofMatrix x) (ofMatrix y)=ofMatrix (x*y) := by
  have mem (t : T) := (mem_carrier A).2 ⟨t,rfl⟩
  apply (operation_value (product_class (h:=h) R) (mem x) (mem y)).trans
  apply congrArg h.tupleCode
  funext i
  simp only [product,productEntry,encode,h.first_pair,h.second_pair,h.tupleEntry_code,Function.comp_apply]
  fin_cases i <;> rfl

theorem zero_eq : fields (h:=h) R 1=ofMatrix (0 : T) := by
  apply congrArg h.tupleCode
  funext i
  fin_cases i <;> rfl

theorem one_eq : fields (h:=h) R 2=ofMatrix (1 : T) := by
  apply congrArg h.tupleCode
  funext i
  fin_cases i <;> rfl

include A in
/-- The triangular ring of Lemma 4.2 in each material GBC model. -/
theorem ring_axioms : RingAxioms h (fields (h:=h) R) := by
  have m (x : T) := (mem_carrier A).2 ⟨x,rfl⟩
  have binF {f : M} {op : M → M} (co : h.ClassMap op)
      (calc_op : ∀ x y : T, ∃ z : T, h.bin (operation (carrier (h:=h) R) (carrier (h:=h) R) co) (ofMatrix x) (ofMatrix y)=ofMatrix z)
      (e : f=operation (carrier (h:=h) R) (carrier (h:=h) R) co) :
      IsFunction r (carrier (h:=h) R) (h.functions (carrier (h:=h) R) (carrier (h:=h) R)) f := by
    rw [e]
    apply operation_func
    intro x mx y my
    obtain ⟨a,rfl⟩ := (mem_carrier A).1 mx
    obtain ⟨b,rfl⟩ := (mem_carrier A).1 my
    obtain ⟨c,eq⟩ := calc_op a b
    exact ((operation_value co mx my).symm.trans eq).symm ▸ m c
  have plus := binF (sum_class (h:=h) R) (fun x y => ⟨x+y,encode_add A x y⟩) rfl
  have times := binF (product_class (h:=h) R) (fun x y => ⟨x*y,encode_mul A x y⟩) rfl
  have cases_of_mem {P : M → Prop} (v : ∀ x : T, P (ofMatrix x)) (x : M) (mx : r x (carrier (h:=h) R)) : P x :=
    ((mem_carrier A).1 mx).elim fun a eq => eq.symm ▸ v a
  refine ⟨⟨(zero_eq A).symm ▸ m 0,plus,?_,?_,?_,?_⟩,(one_eq A).symm ▸ m 1,times,?_,?_,?_,?_,?_⟩
  · exact cases_of_mem fun x => cases_of_mem fun y => cases_of_mem fun z => by
      simp only [show fields (h:=h) R 3=add (h:=h) R from rfl,encode_add A,add_assoc]
  · exact cases_of_mem fun x => by
      simp only [show fields (h:=h) R 3=add (h:=h) R from rfl,zero_eq A,encode_add A,zero_add]
  · exact cases_of_mem fun x => ⟨ofMatrix (-x),m (-x),
      (encode_add A (-x) x).trans ((congrArg ofMatrix (neg_add_cancel x)).trans (zero_eq A).symm)⟩
  · exact cases_of_mem fun x => cases_of_mem fun y => by
      simp only [show fields (h:=h) R 3=add (h:=h) R from rfl,encode_add A,add_comm]
  · exact cases_of_mem fun x => cases_of_mem fun y => cases_of_mem fun z => by
      simp only [show fields (h:=h) R 4=mul (h:=h) R from rfl,encode_mul A,mul_assoc]
  · exact cases_of_mem fun x => by
      simp only [show fields (h:=h) R 4=mul (h:=h) R from rfl,one_eq A,encode_mul A,one_mul]
  · exact cases_of_mem fun x => by
      simp only [show fields (h:=h) R 4=mul (h:=h) R from rfl,one_eq A,encode_mul A,mul_one]
  · exact cases_of_mem fun x => cases_of_mem fun y => cases_of_mem fun z => by
      simp only [show fields (h:=h) R 3=add (h:=h) R from rfl,show fields (h:=h) R 4=mul (h:=h) R from rfl,encode_add A,encode_mul A,mul_add]
  · exact cases_of_mem fun x => cases_of_mem fun y => cases_of_mem fun z => by
      simp only [show fields (h:=h) R 3=add (h:=h) R from rfl,show fields (h:=h) R 4=mul (h:=h) R from rfl,encode_add A,encode_mul A,add_mul]

end TriangularRing
end
end Cotorsion.GBC.InternalModule
