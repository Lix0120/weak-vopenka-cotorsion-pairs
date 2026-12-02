import WvpCpc.GBC.BilinearExtension


namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open Classical

/-- A monoid in the model with zero and with the set of its nonzero elements. -/
structure MaterialMonoidWithZero (h : Model r classes) where
  carrier : M
  basis : M
  zero : M
  one : M
  mul : M → M → M
  mul_class : h.ClassMap (fun p => mul (h.first p) (h.second p))
  nonzero : ∀ x, r x basis ↔ r x carrier ∧ x≠zero
  zero_mem : r zero carrier
  one_mem : r one basis
  closed : ∀ {x y}, r x carrier → r y carrier → r (mul x y) carrier
  zero_mul : ∀ x, r x carrier → mul zero x=zero
  mul_zero : ∀ x, r x carrier → mul x zero=zero
  one_mul : ∀ x, r x carrier → mul one x=x
  mul_one : ∀ x, r x carrier → mul x one=x
  assoc : ∀ {a b c}, r a carrier → r b carrier → r c carrier → mul (mul a b) c=mul a (mul b c)

namespace ContractedMonoidRing
variable (N : Coefficients h) (S : MaterialMonoidWithZero h)
abbrev V := FreeModule.Vector N S.basis
abbrev A := FreeModule.Point (r:=r) S.basis

def elem (s : M) := if s=S.zero then FreeModule.zero N S.basis else FreeModule.basis N S.basis s

theorem elem_class : h.ClassMap (elem N S) := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const _)) (h.classMap_const _)
  (FreeModule.basis_class N (h.classMap_const _) h.classMap_id)

theorem elem_mem {s : M} (m : r s S.carrier) : r (elem N S s) (FreeModule.coefficients N S.basis) := by
  by_cases e : s=S.zero
  · simp only [elem,e,ite_true,FreeModule.zero_mem]
  · simpa only [elem,if_neg e] using FreeModule.basis_mem N ((S.nonzero s).2 ⟨m,e⟩)

def vector (s : M) (m : r s S.carrier) : V N S := ⟨elem N S s,elem_mem N S m⟩

@[simp] theorem vector_zero (m : r S.zero S.carrier) : vector N S S.zero m=0 :=
  Subtype.ext (if_pos rfl)

theorem vector_basis (i : A (h:=h) S) (m : r i.1 S.carrier) : vector N S i.1 m=FreeModule.basisVector N i :=
  Subtype.ext (if_neg ((S.nonzero _).1 i.2).2)

structure Algebra where
  B : FreeModule.Bilinear N S.basis S.basis S.basis
  on_monoid : ∀ a, (ha : r a S.carrier) → ∀ b, (hb : r b S.carrier) →
    B.op (vector N S a ha) (vector N S b hb)=vector N S (S.mul a b) (S.closed ha hb)

theorem exists_algebra : Nonempty (Algebra N S) := by
  let f (p : M) := elem N S (S.mul (h.first p) (h.second p))
  have cf : h.ClassMap f := S.mul_class.comp h (elem_class N S)
  obtain ⟨B,v⟩ := FreeModule.Bilinear.of_basis N cf (fun i hi j hj => by simpa only [f,h.first_pair,h.second_pair] using elem_mem N S (S.closed ((S.nonzero _).1 hi).1 ((S.nonzero _).1 hj).1))
  refine ⟨⟨B,fun a ha b hb => ?_⟩⟩
  by_cases ea : a=S.zero
  · subst a
    simp only [vector_zero,S.zero_mul _ hb,map_zero,LinearMap.zero_apply]
  by_cases eb : b=S.zero
  · subst b
    simp only [vector_zero,S.mul_zero _ ha,map_zero]
  let i : A (h:=h) S := ⟨a,(S.nonzero a).2 ⟨ha,ea⟩⟩
  let j : A (h:=h) S := ⟨b,(S.nonzero b).2 ⟨hb,eb⟩⟩
  rw [vector_basis N S i ha,vector_basis N S j hb]
  exact Subtype.ext (by simpa [f,vector] using v i j)

namespace Algebra
variable {N S} (C : Algebra N S)

def unit : V N S := vector N S S.one ((S.nonzero _).1 S.one_mem).1
def fields : RingFields M := ![FreeModule.coefficients N S.basis,FreeModule.zero N S.basis,(unit (N:=N) (S:=S)).1,FreeModule.add N S.basis,C.B.table]

theorem assoc (x y z : V N S) : C.B.op (C.B.op x y) z=C.B.op x (C.B.op y z) := by
  apply C.B.associative_of_basis N _ x y z
  intro a b c
  have sa := ((S.nonzero _).1 a.2).1
  have sb := ((S.nonzero _).1 b.2).1
  have sc := ((S.nonzero _).1 c.2).1
  rw [← vector_basis N S a sa,← vector_basis N S b sb,← vector_basis N S c sc,C.on_monoid,C.on_monoid,C.on_monoid,C.on_monoid]
  exact Subtype.ext (congrArg (elem N S) (S.assoc sa sb sc))

theorem one_mul (x : V N S) : C.B.op (unit (N:=N) (S:=S)) x=x := by
  apply LinearMap.congr_fun ((C.B.right (unit (N:=N) (S:=S))).ext N (FreeModule.coded_id N _) ?_) x
  intro i
  have si := ((S.nonzero _).1 i.2).1
  change C.B.op (vector N S _ _) (FreeModule.basisVector N i)=FreeModule.basisVector N i
  rw [← vector_basis N S i si,C.on_monoid]
  exact Subtype.ext (congrArg (elem N S) (S.one_mul _ si))

theorem mul_one (x : V N S) : C.B.op x (unit (N:=N) (S:=S))=x := by
  apply LinearMap.congr_fun ((C.B.left (unit (N:=N) (S:=S))).ext N (FreeModule.coded_id N _) ?_) x
  intro i
  have si := ((S.nonzero _).1 i.2).1
  change C.B.op (FreeModule.basisVector N i) (vector N S _ _)=FreeModule.basisVector N i
  rw [← vector_basis N S i si,C.on_monoid]
  exact Subtype.ext (congrArg (elem N S) (S.mul_one _ si))

theorem ring : RingAxioms h C.fields := by
  have b := C.B.value
  refine ⟨(FreeModule.module N S.basis).toAdditive,(unit (N:=N) (S:=S)).2,C.B.func,?_,?_,?_,?_,?_⟩
  · intro x hx y hy z hz
    let a : V N S := ⟨x,hx⟩
    let d : V N S := ⟨y,hy⟩
    let e : V N S := ⟨z,hz⟩
    exact (congrArg (fun t => h.bin C.B.table t z) (b a d)).trans ((b _ e).trans ((congrArg Subtype.val (C.assoc a d e)).trans
      ((b a _).symm.trans (congrArg (h.bin C.B.table x) (b d e).symm))))
  · intro x hx
    exact (b (unit (N:=N) (S:=S)) ⟨x,hx⟩).trans (congrArg Subtype.val (C.one_mul ⟨x,hx⟩))
  · intro x hx
    exact (b ⟨x,hx⟩ (unit (N:=N) (S:=S))).trans (congrArg Subtype.val (C.mul_one ⟨x,hx⟩))
  · intro x hx y hy z hz
    let a : V N S := ⟨x,hx⟩
    let d : V N S := ⟨y,hy⟩
    let e : V N S := ⟨z,hz⟩
    exact (b a (d+e)).trans ((congrArg Subtype.val ((C.B.op a).map_add d e)).trans (congrArg₂ (h.bin (FreeModule.add N _)) (b a d).symm (b a e).symm))
  · intro x hx y hy z hz
    let a : V N S := ⟨x,hx⟩
    let d : V N S := ⟨y,hy⟩
    let e : V N S := ⟨z,hz⟩
    exact (b (a+d) e).trans ((congrArg Subtype.val ((C.B.op.flip e).map_add a d)).trans (congrArg₂ (h.bin (FreeModule.add N _)) (b a e).symm (b d e).symm))

end Algebra

def algebra := (exists_algebra N S).some

theorem ring : RingAxioms h (algebra N S).fields := (algebra N S).ring


end ContractedMonoidRing
end
end Cotorsion.GBC.InternalModule
