import WvpCpc.GBC.RelationalCategory

namespace Cotorsion.GBC.RelationalLanguage.Category
open Wilson InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (C : L.Category)
noncomputable section
open scoped Classical

def basis := h.unionPair (h.upair (Basis.one h) (Basis.one h)) (h.classImage (Basis.ofArrow_class h) C.arrows)
def carrier := h.unionPair (h.upair (Basis.zero h) (Basis.zero h)) C.basis

theorem mem_basis {x : M} : r x C.basis ↔ x=Basis.one h ∨ ∃ t, r t C.arrows ∧ Basis.ofArrow h t=x := by
  simp only [basis,h.mem_unionPair,h.mem_upair,or_self,h.mem_classImage]

theorem mem_carrier {x : M} : r x C.carrier ↔ x=Basis.zero h ∨ x=Basis.one h ∨ ∃ t, r t C.arrows ∧ Basis.ofArrow h t=x := by
  simp only [carrier,h.mem_unionPair,h.mem_upair,or_self,C.mem_basis]

private theorem mul_mem {a b : M} (ha : r a C.carrier) (hb : r b C.carrier) : r (Basis.mul h a b) C.carrier := by
  rcases C.mem_carrier.1 ha with rfl | rfl | ⟨g,hg,rfl⟩
  · exact C.mem_carrier.2 (Or.inl (Basis.zero_mul h _))
  · simpa only [Basis.one_mul] using hb
  rcases C.mem_carrier.1 hb with rfl | rfl | ⟨f,hf,rfl⟩
  · exact C.mem_carrier.2 (Or.inl (Basis.mul_zero h _))
  · simpa only [Basis.mul_one] using ha
  rw [Basis.mul_arrows]
  split_ifs with e
  · exact C.mem_carrier.2 (Or.inr (Or.inr ⟨_,C.comp_mem hf hg e,rfl⟩))
  · exact C.mem_carrier.2 (Or.inl rfl)

private theorem assoc {a b c : M} (ha : r a C.carrier) (hb : r b C.carrier) (hc : r c C.carrier) :
    Basis.mul h (Basis.mul h a b) c = Basis.mul h a (Basis.mul h b c) := by
  rcases C.mem_carrier.1 ha with rfl | rfl | ⟨t,ht,rfl⟩ <;> try simp only [Basis.zero_mul,Basis.one_mul]
  rcases C.mem_carrier.1 hb with rfl | rfl | ⟨g,hg,rfl⟩ <;> try simp only [Basis.zero_mul,Basis.one_mul,Basis.mul_zero,Basis.mul_one]
  rcases C.mem_carrier.1 hc with rfl | rfl | ⟨f,hf,rfl⟩ <;> try simp only [Basis.zero_mul,Basis.one_mul,Basis.mul_zero,Basis.mul_one]
  have src (i j : M) : source h (comp h i j)=source h i := source_tag h _ _ _
  have tgt (i j : M) : target h (comp h i j)=target h j := target_tag h _ _ _
  by_cases gt : target h g=source h t <;> by_cases fg : target h f=source h g <;>
    simp only [Basis.mul_arrows,gt,fg,src,tgt,ite_true,ite_false,Basis.mul_zero,Basis.zero_mul]
  exact congrArg (Basis.ofArrow h) (C.comp_assoc hf hg ht fg gt).symm

def monoid : MaterialMonoidWithZero h where
  carrier := C.carrier
  basis := C.basis
  zero := Basis.zero h
  one := Basis.one h
  mul := Basis.mul h
  mul_class := Basis.mul_class h
  nonzero x := by
    rw [C.mem_carrier,←C.mem_basis]
    constructor
    · intro m
      refine ⟨Or.inr m,?_⟩
      rcases C.mem_basis.1 m with rfl | ⟨t,_,rfl⟩
      · exact Basis.one_ne_zero h
      · exact Basis.ofArrow_ne_zero h t
    · exact fun ⟨m,ne⟩ => m.resolve_left ne
  zero_mem := C.mem_carrier.2 (Or.inl rfl)
  one_mem := C.mem_basis.2 (Or.inl rfl)
  closed := C.mul_mem
  zero_mul x _ := Basis.zero_mul h x
  mul_zero x _ := Basis.mul_zero h x
  one_mul x _ := Basis.one_mul h x
  mul_one x _ := Basis.mul_one h x
  assoc := C.assoc

/-- The unital category algebra over the field with two elements. -/
def algebra := ContractedMonoidRing.algebra (TwoElementRing.coefficients N) C.monoid

theorem algebra_ring : RingAxioms h C.algebra.fields := C.algebra.ring

end
end Cotorsion.GBC.RelationalLanguage.Category
