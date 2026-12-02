import WvpCpc.GBC.PointedModuleTargets
import WvpCpc.GBC.MaterialEvaluation

namespace Cotorsion.GBC.InternalModule
open FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
variable {S : MaterialMonoidWithZero h} (A : ContractedMonoidRing.Algebra N S) {X : Fields M} (B : RightModule h A.fields X)
noncomputable section

def RightModule.points : PointedRightAction S where
  carrier := X 0
  basis := h.diffSet (X 0) (h.upair (X 1) (X 1))
  zero := X 1
  act s x := h.bin (X 3) (ContractedMonoidRing.elem N S s) x
  act_class := ((h.classMap_const _).apply h (h.classMap_first.comp h (ContractedMonoidRing.elem_class N S))).apply h h.classMap_second
  nonzero _ := by simp only [h.mem_diffSet,h.mem_upair,or_self]
  zero_mem := B.zero_mem
  closed hs hx := h.bin_mem B.smul_func (ContractedMonoidRing.elem_mem N S hs) hx
  zero_act x hx := (congrArg (fun a => h.bin (X 3) a x)
    (if_pos rfl : ContractedMonoidRing.elem N S S.zero = FreeModule.zero N S.basis)).trans (B.zero_smul x hx)
  act_zero s hs := B.smul_zero _ (ContractedMonoidRing.elem_mem N S hs)
  one_act x hx := B.one_smul x hx
  mul_act {s t x} hs ht hx := by
    let a := ContractedMonoidRing.vector N S s hs
    let b := ContractedMonoidRing.vector N S t ht
    have eq := (A.B.value a b).trans (congrArg Subtype.val (A.on_monoid _ hs _ ht))
    exact (congrArg (fun p => h.bin (X 3) p x) eq.symm).trans (B.mul_smul _ b.2 _ a.2 _ hx)

namespace PointedRightAction.Extension
variable {P : PointedRightAction S} (E : P.Extension N)

theorem on_points {f : M} (lf : Linear h (A.fields 0) E.fields X f) {s x : M} (hs : r s S.carrier) (hx : r x P.carrier) :
    h.value f (P.elem N (P.act s x)) = (B.points N A).act s (h.value f (P.elem N x)) := by
  let a := ContractedMonoidRing.vector N S s hs
  let v := P.vector N x hx
  have act := (E.B.value a v).trans (congrArg Subtype.val (E.on_action s hs x hx))
  exact (congrArg (h.value f) act.symm).trans (lf.map_smul a.1 a.2 v.1 v.2)

theorem actValue_generator {s x : M} (hs : r s S.carrier) (hx : r x P.carrier) :
    E.actValue N s (P.elem N x) = P.elem N (P.act s x) :=
  (E.B.value (ContractedMonoidRing.vector N S s hs) (P.vector N x hx)).trans (congrArg Subtype.val (E.on_action s hs x hx))

end PointedRightAction.Extension

variable (W : NaturalNumbers h) (R : ContractedMonoidRing.Algebra (TwoElementRing.coefficients W) S) (B : RightModule h R.fields X)

/-- The homomorphism from the free module on the underlying pointed set, δₓ ↦ x. -/
theorem RightModule.counit (F : (B.points (TwoElementRing.coefficients W) R).Extension (TwoElementRing.coefficients W)) :
    ∃ e, Linear h (R.fields 0) F.fields X e ∧ ∀ x, r x (X 0) →
      h.value e ((B.points (TwoElementRing.coefficients W) R).elem (TwoElementRing.coefficients W) x) = x := by
  let Q := B.points (TwoElementRing.coefficients W) R
  have ev := F.hom_to_of_values W R B (h.identity_function (X 0)) (h.identity_value B.zero_mem)
    (fun s hs x hx => (h.identity_value (Q.closed hs hx)).trans (congrArg (Q.act s) (h.identity_value hx).symm))
  obtain ⟨e,⟨he,ee⟩,_⟩ := ev
  exact ⟨e,he,fun x hx => (ee x hx).trans (h.identity_value hx)⟩

end
end Cotorsion.GBC.InternalModule
