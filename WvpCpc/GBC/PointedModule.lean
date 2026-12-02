import WvpCpc.GBC.ContractedMonoidRing

namespace Cotorsion.GBC.InternalModule
open Wilson FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A set with a basepoint and a right action of a monoid with zero. The argument s of act is the scalar. -/
structure PointedRightAction (S : MaterialMonoidWithZero h) where
  carrier : M
  basis : M
  zero : M
  act : M → M → M
  act_class : h.ClassMap (fun p => act (h.first p) (h.second p))
  nonzero : ∀ x, r x basis ↔ r x carrier ∧ x ≠ zero
  zero_mem : r zero carrier
  closed : ∀ {s x}, r s S.carrier → r x carrier → r (act s x) carrier
  zero_act : ∀ x, r x carrier → act S.zero x = zero
  act_zero : ∀ s, r s S.carrier → act s zero = zero
  one_act : ∀ x, r x carrier → act S.one x = x
  mul_act : ∀ {s t x}, r s S.carrier → r t S.carrier → r x carrier → act (S.mul s t) x = act t (act s x)

namespace PointedRightAction
open Classical
variable (N : Coefficients h) {S : MaterialMonoidWithZero h} (P : PointedRightAction S)

def elem (x : M) := if x=P.zero then FreeModule.zero N P.basis else FreeModule.basis N P.basis x

theorem elem_class : h.ClassMap (P.elem N) := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const P.zero))
  (h.classMap_const _) (basis_class N (h.classMap_const _) h.classMap_id)

theorem elem_mem {x : M} (hx : r x P.carrier) : r (P.elem N x) (coefficients N P.basis) := by
  by_cases e : x=P.zero
  · simp only [elem,e,ite_true,FreeModule.zero_mem]
  · simpa only [elem,if_neg e] using basis_mem N ((P.nonzero x).2 ⟨hx,e⟩)

def vector (x : M) (hx : r x P.carrier) : Vector N P.basis := ⟨_,P.elem_mem N hx⟩

@[simp] theorem vector_zero (hx : r P.zero P.carrier) : P.vector N P.zero hx=0 := Subtype.ext (if_pos rfl)
theorem vector_basis (x : Point (r:=r) P.basis) (hx : r x.1 P.carrier) : P.vector N x.1 hx = basisVector N x :=
  Subtype.ext (if_neg ((P.nonzero _).1 x.2).2)

structure Extension where
  B : Bilinear N S.basis P.basis P.basis
  on_action : ∀ s, (hs : r s S.carrier) → ∀ x, (hx : r x P.carrier) →
    B.op (ContractedMonoidRing.vector N S s hs) (P.vector N x hx) = P.vector N (P.act s x) (P.closed hs hx)

/-- Bilinear extension on the nonzero elements of the monoid and the non-basepoint elements of the set. -/
theorem exists_extension : Nonempty (P.Extension N) := by
  let u (p : M) := P.elem N (P.act (h.first p) (h.second p))
  have c : h.ClassMap u := P.act_class.comp h (P.elem_class N)
  obtain ⟨B,e⟩ := Bilinear.of_basis N c (fun s hs x hx => by
    simpa [u] using P.elem_mem N (P.closed ((S.nonzero s).1 hs).1 ((P.nonzero x).1 hx).1))
  refine ⟨B,fun s hs x hx => ?_⟩
  by_cases es : s=S.zero
  · subst s; simp [P.zero_act _ hx]
  by_cases ex : x=P.zero
  · subst x; simp [P.act_zero _ hs]
  let a : Point (r:=r) S.basis := ⟨s,(S.nonzero s).2 ⟨hs,es⟩⟩
  let v : Point (r:=r) P.basis := ⟨x,(P.nonzero x).2 ⟨hx,ex⟩⟩
  rw [ContractedMonoidRing.vector_basis N S a hs,P.vector_basis N v hx]
  exact Subtype.ext (by simpa [u,vector] using e a v)

namespace Extension
variable {N P} (E : P.Extension N) (A : ContractedMonoidRing.Algebra N S)

def fields : Fields M := ![coefficients N P.basis,FreeModule.zero N P.basis,FreeModule.add N P.basis,E.B.table]

theorem one (x : Vector N P.basis) : E.B.op (ContractedMonoidRing.Algebra.unit (N:=N) (S:=S)) x=x := by
  apply LinearMap.congr_fun ((E.B.right _).ext N (coded_id N _) ?_) x
  intro i
  have hi := ((P.nonzero _).1 i.2).1
  change E.B.op (ContractedMonoidRing.vector N S _ _) (basisVector N i) = basisVector N i
  rw [← P.vector_basis N i hi,E.on_action]
  exact Subtype.ext (congrArg (P.elem N) (P.one_act i.1 hi))

theorem assoc (a b : ContractedMonoidRing.V N S) (x : Vector N P.basis) :
    E.B.op (A.B.op b a) x = E.B.op a (E.B.op b x) := by
  apply LinearMap.congr_fun (((E.B.left x).comp N (A.B.right b)).ext N (E.B.left (E.B.op b x)) ?_) a
  intro i
  let t := basisVector N i
  apply LinearMap.congr_fun (((E.B.left x).comp N (A.B.left t)).ext N ((E.B.right t).comp N (E.B.left x)) ?_) b
  intro j
  let s := basisVector N j
  apply LinearMap.congr_fun ((E.B.right (A.B.op s t)).ext N ((E.B.right t).comp N (E.B.right s)) ?_) x
  intro k
  have it := ((S.nonzero _).1 i.2).1
  have js := ((S.nonzero _).1 j.2).1
  have kx := ((P.nonzero _).1 k.2).1
  change E.B.op (A.B.op (basisVector N j) (basisVector N i)) (basisVector N k) =
    E.B.op (basisVector N i) (E.B.op (basisVector N j) (basisVector N k))
  rw [← ContractedMonoidRing.vector_basis N S j js,← ContractedMonoidRing.vector_basis N S i it,← P.vector_basis N k kx,
    A.on_monoid,E.on_action,E.on_action,E.on_action]
  exact Subtype.ext (congrArg (P.elem N) (P.mul_act js it kx))

/-- The right module over the contracted monoid ring associated to a pointed action. -/
theorem module : RightModule h A.fields E.fields := by
  have ef := E.B.value
  have ar := A.B.value
  refine ⟨(FreeModule.module N P.basis).toAdditive,E.B.func,fun x hx => ?_,fun a ha b hb x hx => ?_,fun a ha x hx y hy => ?_,
    fun a ha => ?_,fun a ha b hb x hx => ?_,fun x hx => ?_⟩
  · let v : Vector N P.basis := ⟨x,hx⟩
    exact (ef _ v).trans (congrArg Subtype.val (E.one v))
  · let s : ContractedMonoidRing.V N S := ⟨a,ha⟩
    let t : ContractedMonoidRing.V N S := ⟨b,hb⟩
    let v : Vector N P.basis := ⟨x,hx⟩
    exact (congrArg (fun d => h.bin E.B.table d x) (ar t s)).trans ((ef _ v).trans ((congrArg Subtype.val (E.assoc A s t v)).trans
      ((ef s _).symm.trans (congrArg (h.bin E.B.table a) (ef t v).symm))))
  · let s : ContractedMonoidRing.V N S := ⟨a,ha⟩
    let v : Vector N P.basis := ⟨x,hx⟩
    let w : Vector N P.basis := ⟨y,hy⟩
    exact (ef s (v+w)).trans ((congrArg Subtype.val ((E.B.op s).map_add v w)).trans
      (congrArg₂ (h.bin (FreeModule.add N P.basis)) (ef s v).symm (ef s w).symm))
  · let s : ContractedMonoidRing.V N S := ⟨a,ha⟩
    exact (ef s 0).trans (congrArg Subtype.val (map_zero (E.B.op s)))
  · let s : ContractedMonoidRing.V N S := ⟨a,ha⟩
    let t : ContractedMonoidRing.V N S := ⟨b,hb⟩
    let v : Vector N P.basis := ⟨x,hx⟩
    exact (ef (s+t) v).trans ((congrArg Subtype.val ((E.B.op.flip v).map_add s t)).trans
      (congrArg₂ (h.bin (FreeModule.add N P.basis)) (ef s v).symm (ef t v).symm))
  · let v : Vector N P.basis := ⟨x,hx⟩
    exact (ef 0 v).trans (congrArg Subtype.val (map_zero (E.B.op.flip v)))

end Extension
end PointedRightAction
end
end Cotorsion.GBC.InternalModule
