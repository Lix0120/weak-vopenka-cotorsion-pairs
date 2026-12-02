import WvpCpc.GBC.CoherentRegular
import WvpCpc.GBC.PointedEvaluation
import WvpCpc.GBC.PointedModuleMaps

namespace Cotorsion.GBC.InternalModule
open Wilson InverseSystem.Material FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {k : Coefficients h}

def MaterialMonoidWithZero.regular (S : MaterialMonoidWithZero h) : PointedRightAction S where
  carrier := S.carrier
  basis := S.basis
  zero := S.zero
  act s x := S.mul x s
  act_class := by simpa only [Function.comp_def,h.first_pair,h.second_pair] using
    (h.classMap_second.pair h h.classMap_first).comp h S.mul_class
  nonzero := S.nonzero
  zero_mem := S.zero_mem
  closed s x := S.closed x s
  zero_act x mx := S.mul_zero x mx
  act_zero s ms := S.zero_mul s ms
  one_act x mx := S.mul_one x mx
  mul_act s t x := (S.assoc x s t).symm

variable {S : MaterialMonoidWithZero h}

def ContractedMonoidRing.Algebra.regularExtension (A : ContractedMonoidRing.Algebra k S) :
    S.regular.Extension k where
  B := {
    op := A.B.op.flip
    table := rightRegular h A.fields 3
    func := (rightRegular_module h A.ring).smul_func
    value a x := (rightRegular_mul h a.2 x.2).trans (A.B.value x a) }
  on_action s ms x mx := A.on_monoid x mx s ms

/-- A pointed retract of the regular action gives a summand of the right regular module. -/
theorem PointedRightAction.Extension.summand_of_cyclic {P : PointedRightAction S} (E : P.Extension k)
    (A : ContractedMonoidRing.Algebra k S) {g : M} (mg : r g P.carrier) {embed : M → M} (ce : h.ClassMap embed)
    (mem : ∀ x, r x P.carrier → r (embed x) S.carrier) (ez : embed P.zero=S.zero)
    (equivariant : ∀ s, r s S.carrier → ∀ x, r x P.carrier → embed (P.act s x)=S.mul (embed x) s)
    (orbit : ∀ x, r x P.carrier → P.act (embed x) g=x) :
    ∃ i p, Linear h (A.fields 0) E.fields (rightRegular h A.fields) i ∧
      Linear h (A.fields 0) (rightRegular h A.fields) E.fields p ∧
      h.compose i p=h.identity (E.fields 0) := by
  let R := A.regularExtension
  let G := P.vector k g mg
  obtain ⟨_,u,fu,ev,_⟩ := ce.onSet h P.carrier
  have fcu := h.IsFunction_of_values fu (fun x mx => (ev x mx).symm ▸ mem x mx)
  obtain ⟨i,li,value⟩ := PointedRightAction.induced_map k E R A fcu ((ev _ P.zero_mem).trans ez) (fun s ms x mx => by
    change h.value u (P.act s x)=S.mul (h.value u x) s
    rw [ev _ (P.closed ms mx),ev _ mx,equivariant s ms x mx])
  have incl : Linear h (A.fields 0) E.fields (rightRegular h A.fields) i := li
  obtain ⟨p,⟨lp,one⟩,_⟩ := rightRegular_hom h A.ring (E.module A) G.2
  refine ⟨i,p,incl,lp,E.hom_ext k E A (incl.compose h (E.module A) lp) (Linear.identity h E.fields (E.module A)) ?_⟩
  intro x
  have mx := ((P.nonzero _).1 x.2).1
  let v := P.vector k x.1 mx
  have e : h.value i v.1=(ContractedMonoidRing.vector k S (h.value u x.1) (h.value_mem fcu mx)).1 := value x.1 mx
  let sc := ContractedMonoidRing.vector k S (h.value u x.1) (h.value_mem fcu mx)
  change h.value (h.compose i p) (basisVector k x).1=h.value (h.identity (E.fields 0)) (basisVector k x).1
  rw [← P.vector_basis k x mx,h.compose_value incl.func v.2,h.identity_value (show r v.1 (E.fields 0) from v.2),e]
  change h.value p sc.1 = v.1
  rw [rightRegular_hom_value h A.ring lp sc.2,one]
  change h.bin E.B.table sc.1 G.1 = v.1
  rw [E.B.value sc G]
  have act := E.on_action (h.value u x.1) (h.value_mem fcu mx) g mg
  exact (congrArg Subtype.val act).trans (congrArg (P.elem k) ((congrArg (fun s => P.act s g) (ev x.1 mx)).trans (orbit x.1 mx)))

end
end Cotorsion.GBC.InternalModule
