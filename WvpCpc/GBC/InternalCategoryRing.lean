import WvpCpc.GBC.ContractedMonoidRing
import WvpCpc.GBC.CategoryRingSize

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h) (I : M)
noncomputable section

def monoidWithZero : MaterialMonoidWithZero h where
  carrier := Basis.monoid h I
  basis := Basis.basis h I
  zero := Basis.zero h
  one := Basis.one h
  mul := Basis.mul h
  mul_class := Basis.mul_class h
  nonzero x := by
    rw [Basis.mem_basis h,Basis.mem_monoid h]
    constructor
    · intro m
      refine ⟨Or.inr m,?_⟩
      rcases m with rfl|⟨_,_,rfl⟩
      · exact Basis.one_ne_zero h
      · exact Basis.ofArrow_ne_zero h _
    · exact fun ⟨m,ne⟩ => m.resolve_left ne
  zero_mem := (Basis.mem_monoid h).2 (Or.inl rfl)
  one_mem := (Basis.mem_basis h).2 (Or.inl rfl)
  closed := Basis.mul_mem h
  zero_mul x _ := Basis.zero_mul h x
  mul_zero x _ := Basis.mul_zero h x
  one_mul x _ := Basis.one_mul h x
  mul_one x _ := Basis.mul_one h x
  assoc := Basis.mul_assoc h

abbrev categoryAlgebra := ContractedMonoidRing.algebra N (monoidWithZero (h:=h) I)

theorem categoryRing : RingAxioms h (categoryAlgebra N I).fields := (categoryAlgebra N I).ring

theorem categoryRing_le_continuum (N : NaturalNumbers h) : ∃ f, Injection h ((categoryAlgebra (Coefficients.integer N) N.set).fields 0) (h.powerSet N.set) f :=
  Basis.group_le_continuum N

def generator (t : M) (ht : r t (arrows h I)) : ContractedMonoidRing.V N (monoidWithZero (h:=h) I) :=
  ContractedMonoidRing.vector N (monoidWithZero (h:=h) I) (Basis.ofArrow h t) ((Basis.mem_monoid h).2 (Or.inr (Or.inr ⟨_,ht,rfl⟩)))

theorem generator_mul {s t : M} (hs : r s (arrows h I)) (ht : r t (arrows h I)) (e : target h s=source h t) :
    (categoryAlgebra N I).B.op (generator N I t ht) (generator N I s hs)=generator N I (comp h s t) (comp_mem h hs ht e) := by
  unfold generator
  rw [ContractedMonoidRing.Algebra.on_monoid]
  exact Subtype.ext (congrArg (ContractedMonoidRing.elem N (monoidWithZero (h:=h) I)) ((Basis.mul_arrows h s t).trans (if_pos e)))

theorem generator_mul_zero {s t : M} (hs : r s (arrows h I)) (ht : r t (arrows h I)) (e : target h s≠source h t) :
    (categoryAlgebra N I).B.op (generator N I t ht) (generator N I s hs)=0 := by
  unfold generator
  rw [ContractedMonoidRing.Algebra.on_monoid]
  apply Subtype.ext
  exact (congrArg (ContractedMonoidRing.elem N (monoidWithZero (h:=h) I)) ((Basis.mul_arrows h s t).trans (if_neg e))).trans (if_pos rfl)

end
end Cotorsion.GBC.BoundedGraph
