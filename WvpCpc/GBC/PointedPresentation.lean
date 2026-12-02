import WvpCpc.GBC.PointedEvaluation

namespace Cotorsion.GBC.InternalModule.PointedRightAction
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {S : MaterialMonoidWithZero h} {P Q : PointedRightAction S}
noncomputable section
open scoped Classical

/-- Generators at the stages, with the factorization through the image of a generator. -/
structure Presentation (P : PointedRightAction S) where
  stages : M
  le : M → M → Prop
  inc : M → M
  inc_class : h.ClassMap inc
  inc_basis : ∀ d, r d stages → r (inc d) P.basis
  id : M → M
  id_mem : ∀ d, r d stages → r (id d) S.carrier
  fixed : ∀ d, r d stages → P.act (id d) (inc d)=inc d
  res : M → M → M
  res_mem : ∀ d, r d stages → ∀ e, r e stages → le d e → r (res d e) S.carrier
  res_inc : ∀ d, r d stages → ∀ e, r e stages → le d e → P.act (res d e) (inc e)=inc d
  image : M → M
  image_class : h.ClassMap image
  image_mem : ∀ x, r x P.basis → r (image x) stages
  factor : M → M
  factor_class : h.ClassMap factor
  factor_mem : ∀ x, r x P.basis → r (factor x) S.carrier
  factor_inc : ∀ x, r x P.basis → P.act (factor x) (inc (image x))=x
  image_inc : ∀ d, r d stages → image (inc d)=d
  factor_id : ∀ d, r d stages → factor (inc d)=id d
  factor_zero : ∀ s, r s S.carrier → ∀ x, r x P.basis → P.act s x=P.zero → S.mul (factor x) s=S.zero
  factor_comp : ∀ s, r s S.carrier → ∀ x, r x P.basis → P.act s x≠P.zero →
    le (image (P.act s x)) (image x) ∧ S.mul (factor x) s =
      S.mul (res (image (P.act s x)) (image x)) (factor (P.act s x))

namespace Extension
variable (N : Coefficients h) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)

def actValue (s x : M) := h.bin F.B.table (ContractedMonoidRing.elem N S s) x

theorem actValue_mem {s x : M} (hs : r s S.carrier) (hx : r x (coefficients N Q.basis)) :
    r (F.actValue N s x) (coefficients N Q.basis) := by
  let a := ContractedMonoidRing.vector N S s hs
  let v : Vector N Q.basis := ⟨x,hx⟩
  change r (h.bin F.B.table a.1 v.1) _
  rw [F.B.value a v]
  exact (F.B.op a v).2

include A in
theorem actValue_mul {s t x : M} (hs : r s S.carrier) (ht : r t S.carrier) (hx : r x (coefficients N Q.basis)) :
    F.actValue N (S.mul s t) x = F.actValue N t (F.actValue N s x) := by
  let a := ContractedMonoidRing.vector N S s hs
  let b := ContractedMonoidRing.vector N S t ht
  let v : Vector N Q.basis := ⟨x,hx⟩
  apply (F.B.value (ContractedMonoidRing.vector N S _ (S.closed hs ht)) v).trans
  rw [← A.on_monoid s hs t ht]
  exact (congrArg Subtype.val (F.assoc A b a v)).trans ((F.B.value b (F.B.op a v)).symm.trans (congrArg (F.actValue N t) (F.B.value a v).symm))

theorem actValue_zero {x : M} (hx : r x (coefficients N Q.basis)) :
    F.actValue N S.zero x=FreeModule.zero N Q.basis := by
  let v : Vector N Q.basis := ⟨x,hx⟩
  apply (F.B.value (ContractedMonoidRing.vector N S S.zero S.zero_mem) v).trans
  rw [ContractedMonoidRing.vector_zero]
  exact congrArg Subtype.val (map_zero (F.B.op.flip v))

theorem actValue_null {s : M} (hs : r s S.carrier) :
    F.actValue N s (FreeModule.zero N Q.basis)=FreeModule.zero N Q.basis := by
  let a := ContractedMonoidRing.vector N S s hs
  exact (F.B.value a 0).trans (congrArg Subtype.val (map_zero (F.B.op a)))

end Extension
namespace Presentation
variable (N : Coefficients h) (D : Presentation P) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)

/-- An internal function on the stages with values in the corners, compatible with restriction. -/
structure Section (z : M) : Prop where
  func : IsFunction r D.stages (coefficients N Q.basis) z
  fixed : ∀ d, r d D.stages → F.actValue N (D.id d) (h.value z d) = h.value z d
  restrict : ∀ d, r d D.stages → ∀ e, r e D.stages → D.le d e →
    F.actValue N (D.res d e) (h.value z e)=h.value z d

def evaluate (t : M) :=
  h.table (fun p => h.value (h.first p) (D.inc (h.second p)))
    (h.classMap_first.apply h (h.classMap_second.comp h D.inc_class)) t D.stages

theorem evaluate_value (t : M) (d : M) (hd : r d D.stages) : h.value (D.evaluate t) d=h.value t (D.inc d) := by
  simp only [evaluate,h.table_val _ _ _ _ hd,h.first_pair,h.second_pair]

theorem evaluate_section {t : M} (T : Extension.Values N F (P:=P) t) : D.Section N F (D.evaluate t) := by
  have ft := (h.table_function (h.classMap_first.apply h (h.classMap_second.comp h D.inc_class)) t D.stages).choose_spec.1
  have ic (d : M) (hd : r d D.stages) := ((P.nonzero _).1 (D.inc_basis d hd)).1
  refine ⟨h.IsFunction_of_values ft (fun d hd => (D.evaluate_value t d hd).symm ▸ h.value_mem T.func (ic d hd)),?_,?_⟩
  · intro d hd
    rw [D.evaluate_value t d hd]
    exact (T.restrict _ (D.id_mem d hd) _ (ic d hd)).symm.trans (congrArg (h.value t) (D.fixed d hd))
  · intro d hd e he de
    rw [D.evaluate_value t d hd,D.evaluate_value t e he]
    exact (T.restrict _ (D.res_mem d hd e he de) _ (ic e he)).symm.trans (congrArg (h.value t) (D.res_inc d hd e he de))

def assign (z x : M) := if x=P.zero then FreeModule.zero N Q.basis else F.actValue N (D.factor x) (h.value z (D.image x))

theorem assign_class (z : M) : h.ClassMap (D.assign N F z) := by
  apply Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const P.zero)) (h.classMap_const _)
  exact ((h.classMap_const F.B.table).apply h (D.factor_class.comp h (ContractedMonoidRing.elem_class N S))).apply h
    ((h.classMap_const z).apply h D.image_class)

theorem assign_mem {z : M} (Z : D.Section N F z) {x : M} (hx : r x P.carrier) : r (D.assign N F z x) (coefficients N Q.basis) := by
  by_cases e : x=P.zero
  · simpa only [assign,if_pos e] using FreeModule.zero_mem N Q.basis
  · have xb := (P.nonzero _).2 ⟨hx,e⟩
    simpa only [assign,if_neg e] using F.actValue_mem N (D.factor_mem x xb) (h.value_mem Z.func (D.image_mem x xb))

include A in
theorem assign_restrict {z : M} (Z : D.Section N F z) {s x : M} (hs : r s S.carrier) (hx : r x P.carrier) :
    D.assign N F z (P.act s x) = F.actValue N s (D.assign N F z x) := by
  by_cases ex : x=P.zero
  · subst x
    simp only [P.act_zero _ hs,assign,ite_true,F.actValue_null N hs]
  have xb := (P.nonzero _).2 ⟨hx,ex⟩
  have dx := D.image_mem x xb
  have mx := h.value_mem Z.func dx
  have xf := D.factor_mem x xb
  by_cases ey : P.act s x=P.zero
  · rw [assign,if_pos ey,assign,if_neg ex,← F.actValue_mul N A xf hs mx,D.factor_zero s hs x xb ey,F.actValue_zero N mx]
  · have yb := (P.nonzero _).2 ⟨P.closed hs hx,ey⟩
    obtain ⟨le,eq⟩ := D.factor_comp s hs x xb ey
    have dy := D.image_mem _ yb
    rw [assign,if_neg ey,assign,if_neg ex,← F.actValue_mul N A xf hs mx,eq,
      F.actValue_mul N A (D.res_mem _ dy _ dx le) (D.factor_mem _ yb) mx,Z.restrict _ dy _ dx le]

theorem assign_inc {z : M} (Z : D.Section N F z) (d : M) (hd : r d D.stages) : D.assign N F z (D.inc d)=h.value z d := by
  rw [assign,if_neg ((P.nonzero _).1 (D.inc_basis d hd)).2,D.image_inc d hd,D.factor_id d hd,Z.fixed d hd]

include A in
theorem existsUnique_values {z : M} (Z : D.Section N F z) :
    ∃! t, Extension.Values N F (P:=P) t ∧ D.evaluate t=z := by
  obtain ⟨_,t,ft,ev,_⟩ := (D.assign_class N F z).onSet h P.carrier
  have T : Extension.Values N F (P:=P) t := ⟨h.IsFunction_of_values ft (fun x hx => (ev x hx).symm ▸ D.assign_mem N F Z hx),
    (ev _ P.zero_mem).trans (if_pos rfl),fun s hs x hx => (ev _ (P.closed hs hx)).trans
      ((D.assign_restrict N F A Z hs hx).trans (congrArg (F.actValue N s) (ev _ hx).symm))⟩
  have eq := h.function_ext (D.evaluate_section N F T).func Z.func (fun d hd => (D.evaluate_value t d hd).trans
    ((ev _ ((P.nonzero _).1 (D.inc_basis d hd)).1).trans (D.assign_inc N F Z d hd)))
  refine ⟨t,⟨T,eq⟩,?_⟩
  rintro w ⟨W,ew⟩
  apply h.function_ext W.func T.func
  intro x hx
  by_cases ex : x=P.zero
  · exact ex ▸ W.zero.trans T.zero.symm
  · have xb := (P.nonzero _).2 ⟨hx,ex⟩
    have di := D.image_mem x xb
    have ic := ((P.nonzero _).1 (D.inc_basis _ di)).1
    have ec := (D.evaluate_value w _ di).symm.trans (congrArg (fun a => h.value a (D.image x)) ew)
    exact (congrArg (h.value w) (D.factor_inc x xb).symm).trans ((W.restrict _ (D.factor_mem x xb) _ ic).trans
      ((congrArg (F.actValue N (D.factor x)) ec).trans ((if_neg ex : D.assign N F z x = _).symm.trans (ev x hx).symm)))

def sectionEquiv (A : ContractedMonoidRing.Algebra N S) : {t // Extension.Values N F (P:=P) t} ≃ {z // D.Section N F z} where
  toFun t := ⟨_,D.evaluate_section N F t.2⟩
  invFun z := ⟨_,(D.existsUnique_values N F A z.2).choose_spec.1.1⟩
  left_inv t := Subtype.ext ((D.existsUnique_values N F A (D.evaluate_section N F t.2)).choose_spec.2 _ ⟨t.2,rfl⟩).symm
  right_inv z := Subtype.ext (D.existsUnique_values N F A z.2).choose_spec.1.2

/-- Evaluation on the inclusions identifies internal module homomorphisms with compatible families. -/
def homEquiv (E : P.Extension N) : {g // Linear h (A.fields 0) E.fields F.fields g} ≃ {z // D.Section N F z} :=
  (E.homEquiv N F A).trans (D.sectionEquiv N F A)

end Presentation
end
end Cotorsion.GBC.InternalModule.PointedRightAction
