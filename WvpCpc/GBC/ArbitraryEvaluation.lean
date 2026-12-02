import WvpCpc.GBC.UnderlyingAction

namespace Cotorsion.GBC.InternalModule.PointedRightAction.Presentation
open FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {S : MaterialMonoidWithZero h} {P : PointedRightAction S} (D : Presentation P) (N : Coefficients h)
noncomputable section

/-- The inverse limit of the corners of an arbitrary internal right module. -/
structure ModuleSection (X : Fields M) (z : M) : Prop where
  func : IsFunction r D.stages (X 0) z
  fixed : ∀ i, r i D.stages → h.bin (X 3) (ContractedMonoidRing.elem N S (D.id i)) (h.value z i)=h.value z i
  restrict : ∀ i, r i D.stages → ∀ j, r j D.stages → D.le i j →
    h.bin (X 3) (ContractedMonoidRing.elem N S (D.res i j)) (h.value z j) = h.value z i

variable (E : P.Extension N) (A : ContractedMonoidRing.Algebra N S) {X : Fields M} (B : RightModule h A.fields X)
include B in
theorem section_of_hom {f : M} (lin : Linear h (A.fields 0) E.fields X f) : D.ModuleSection N X (D.evalHom N f) := by
  let t := Extension.evaluate (P:=P) N f
  have ft := (h.table_function (h.classMap_first.apply h (h.classMap_second.comp h D.inc_class)) t D.stages).choose_spec.1
  have ic (d : M) (hd : r d D.stages) := ((P.nonzero _).1 (D.inc_basis d hd)).1
  refine ⟨h.IsFunction_of_values ft (fun d hd => (D.evalHom_value N hd).symm ▸ h.value_mem lin.func (P.elem_mem N (ic d hd))),?_,?_⟩
  · intro i hi
    rw [D.evalHom_value N hi]
    exact (E.on_points N A B lin (D.id_mem i hi) (ic i hi)).symm.trans (congrArg (fun x => h.value f (P.elem N x)) (D.fixed i hi))
  · intro i hi j hj ij
    rw [D.evalHom_value N hi,D.evalHom_value N hj]
    exact (E.on_points N A B lin (D.res_mem i hi j hj ij) (ic j hj)).symm.trans (congrArg (fun x => h.value f (P.elem N x)) (D.res_inc i hi j hj ij))

variable (W : NaturalNumbers h)
local notation "K" => TwoElementRing.coefficients W
variable (L : P.Extension (TwoElementRing.coefficients W)) (R : ContractedMonoidRing.Algebra (TwoElementRing.coefficients W) S)
variable (C : RightModule h R.fields X)

include C in
theorem eq_of_evaluation {f g : M} (lf : Linear h (R.fields 0) L.fields X f) (lg : Linear h (R.fields 0) L.fields X g)
    (eq : D.evalHom K f = D.evalHom K g) : f=g := by
  apply L.hom_ext_to W R C lf lg
  intro x
  have xi := ((P.nonzero _).1 x.2).1
  have dx := D.image_mem x.1 x.2
  have inc := ((P.nonzero _).1 (D.inc_basis _ dx)).1
  have ec := (D.evalHom_value K dx).symm.trans ((congrArg (fun t => h.value t (D.image x.1)) eq).trans (D.evalHom_value K dx))
  rw [←P.vector_basis K x xi]
  change h.value f (P.elem K x.1) = h.value g (P.elem K x.1)
  have ef := L.on_points K R C lf (D.factor_mem x.1 x.2) inc
  have eg := L.on_points K R C lg (D.factor_mem x.1 x.2) inc
  rw [D.factor_inc x.1 x.2] at ef eg
  exact ef.trans ((congrArg ((C.points K R).act (D.factor x.1)) ec).trans eg.symm)

include C in
theorem existsUnique_hom_of_section {z : M} (Z : D.ModuleSection K X z) :
    ∃! f, Linear h (R.fields 0) L.fields X f ∧ D.evalHom K f=z := by
  let Q := C.points K R
  let F := (Q.exists_extension K).some
  obtain ⟨e,le,ee⟩ := C.counit W R F
  let cz := ((h.classMap_const z).apply h h.classMap_id).comp h (Q.elem_class K)
  obtain ⟨_,v,fv,ev,_⟩ := cz.onSet h D.stages
  have vm (d : M) (hd : r d D.stages) : h.value v d = Q.elem K (h.value z d) := ev d hd
  have vz (d : M) (hd : r d D.stages) : r (h.value z d) Q.carrier := h.value_mem Z.func hd
  have V : D.Section K F v := by
    refine ⟨h.IsFunction_of_values fv (fun d hd => (vm _ hd).symm ▸ Q.elem_mem K (vz _ hd)),?_,?_⟩
    · intro i hi
      rw [vm i hi,F.actValue_generator K (D.id_mem i hi) (vz i hi)]
      exact congrArg (Q.elem K) (Z.fixed i hi)
    · intro i hi j hj ij
      rw [vm i hi,vm j hj,F.actValue_generator K (D.res_mem i hi j hj ij) (vz j hj)]
      exact congrArg (Q.elem K) (Z.restrict i hi j hj ij)
  let eqv := D.homEquiv K F R L
  obtain ⟨⟨g,lg⟩,image⟩ := eqv.surjective ⟨v,V⟩
  have im : D.evalHom K g=v := congrArg Subtype.val image
  let f := h.compose g e
  have lf : Linear h (R.fields 0) L.fields X f := Linear.compose h (L.module R) lg le
  have ef : D.evalHom K f=z := by
    apply h.function_ext (D.section_of_hom K L R C lf).func Z.func
    intro d hd
    have inc := ((P.nonzero _).1 (D.inc_basis d hd)).1
    have vg := (D.evalHom_value K hd).symm.trans ((congrArg (fun t => h.value t d) im).trans (vm d hd))
    exact (D.evalHom_value K hd).trans ((h.compose_value lg.func (P.elem_mem K inc)).trans ((congrArg (h.value e) vg).trans (ee _ (vz d hd))))
  exact ⟨f,⟨lf,ef⟩,fun g ⟨lg,eg⟩ => D.eq_of_evaluation W L R C lg lf (eg.trans ef.symm)⟩

include C in
theorem module_evaluation : ∃ Z e, (∀ z, r z Z ↔ D.ModuleSection K X z) ∧
    Injection h (homs (h:=h) (R.fields 0) L.fields X) Z e ∧ Surjection h (homs (h:=h) (R.fields 0) L.fields X) Z e ∧
    ∀ g, Linear h (R.fields 0) L.fields X g → ∀ d, r d D.stages → h.value (h.value e g) d = h.value g (P.elem K (D.inc d)) := by
  let U := homs (h:=h) (R.fields 0) L.fields X
  obtain ⟨Z,e,ff,ev,sur⟩ := (D.evalHom_class K).onSet h U
  refine ⟨Z,e,fun z => ?_,⟨ff,?_⟩,⟨ff,?_⟩,fun g lg d hd => (congrArg (fun t => h.value t d) (ev g (mem_homs.2 lg))).trans (D.evalHom_value K hd)⟩
  · constructor
    · intro hz
      obtain ⟨g,mg,rfl⟩ := (sur z).1 hz
      exact D.section_of_hom K L R C (mem_homs.1 mg)
    · intro compatible
      obtain ⟨g,⟨lg,eg⟩,_⟩ := D.existsUnique_hom_of_section W L R C compatible
      exact (sur z).2 ⟨g,mem_homs.2 lg,eg.symm⟩
  · intro a ma b mb eqn
    exact D.eq_of_evaluation W L R C (mem_homs.1 ma) (mem_homs.1 mb) ((ev _ ma).symm.trans (eqn.trans (ev _ mb)))
  · intro z hz
    obtain ⟨g,mg,rfl⟩ := (sur z).1 hz
    exact ⟨g,mg,ev _ mg⟩

end
end Cotorsion.GBC.InternalModule.PointedRightAction.Presentation
