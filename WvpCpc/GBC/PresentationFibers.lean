import WvpCpc.GBC.ArbitraryEvaluation
import WvpCpc.GBC.UniqueLifts

namespace Cotorsion.GBC.InternalModule.PointedRightAction.Presentation
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {S : MaterialMonoidWithZero h} {P : PointedRightAction S} (D : Presentation P)
variable (k : Coefficients h)
noncomputable section

abbrev delta (i : M) := P.elem k (D.inc i)
abbrev actionValue (X : Fields M) (s x : M) := h.bin (X 3) (ContractedMonoidRing.elem k S s) x

theorem delta_mem {i : M} (mi : r i D.stages) : r (D.delta k i) (FreeModule.coefficients k P.basis) :=
  P.elem_mem k (((P.nonzero _).1 (D.inc_basis _ mi)).1)

theorem delta_fixed (B : P.Extension k) {i : M} (mi : r i D.stages) :
    actionValue (S:=S) k B.fields (D.id i) (D.delta k i)=D.delta k i :=
  (B.actValue_generator k (D.id_mem _ mi) (((P.nonzero _).1 (D.inc_basis _ mi)).1)).trans
    (congrArg (P.elem k) (D.fixed _ mi))

theorem delta_restrict (B : P.Extension k) {i v : M} (mi : r i D.stages) (mv : r v D.stages) (iv : D.le i v) :
    actionValue (S:=S) k B.fields (D.res i v) (D.delta k v)=D.delta k i :=
  (B.actValue_generator k (D.res_mem _ mi _ mv iv) (((P.nonzero _).1 (D.inc_basis _ mv)).1)).trans
    (congrArg (P.elem k) (D.res_inc _ mi _ mv iv))

def LiftAt (E : Fields M) (q i x : M) := r x (E 0) ∧ actionValue (S:=S) k E (D.id i) x=x ∧ h.value q x=D.delta k i

theorem liftAt_class (ci : h.ClassMap D.id) (E : Fields M) (q : M) :
    {p | D.LiftAt k E q (h.first p) (h.second p)} ∈ classes := by
  have scalar := (h.classMap_first.comp h ci).comp h (ContractedMonoidRing.elem_class k S)
  exact h.class_conj (h.classMap_second.membership h (h.classMap_const (E 0)))
    (h.class_conj ((((h.classMap_const (E 3)).apply h scalar).apply h h.classMap_second).equalizer h h.classMap_second)
      (((h.classMap_const q).apply h h.classMap_second).equalizer h ((h.classMap_first.comp h D.inc_class).comp h (P.elem_class k))))

variable {E K : Fields M} {j q : M} (B : P.Extension k) (R : ContractedMonoidRing.Algebra k S)
variable (mE : RightModule h R.fields E) (seq : ExactSequence h (R.fields 0) K E B.fields j q)

include mE seq in
theorem liftAt_nonempty {i : M} (mi : r i D.stages) (idem : S.mul (D.id i) (D.id i)=D.id i) :
    ∃ x, D.LiftAt k E q i x := by
  let Q := mE.points k R
  have idm := D.id_mem _ mi
  obtain ⟨y,my,e⟩ := seq.surjective _ (D.delta_mem k mi)
  exact ⟨Q.act (D.id i) y,Q.closed idm my,
    (Q.mul_act idm idm my).symm.trans (congrArg (fun s => Q.act s y) idem),
    (seq.right.map_smul _ (ContractedMonoidRing.elem_mem k S idm) _ my).trans
      ((congrArg (actionValue (S:=S) k B.fields (D.id i)) e).trans (D.delta_fixed k B mi))⟩

include mE seq in
theorem exists_origins (ci : h.ClassMap D.id) (idem : ∀ i, r i D.stages → S.mul (D.id i) (D.id i)=D.id i) :
    ∃ o : M → M, h.ClassMap o ∧ ∀ i, r i D.stages → D.LiftAt k E q i (o i) := by
  obtain ⟨o,co,choose⟩ := h.choiceMap (D.liftAt_class k ci E q)
  have rel (i x : M) : Rel r {p | D.LiftAt k E q (h.first p) (h.second p)} i x ↔ D.LiftAt k E q i x := by simp [h.rel_iff]
  refine ⟨o,co,fun i mi => (rel _ _).1 (choose i ?_)⟩
  obtain ⟨x,mx⟩ := D.liftAt_nonempty k B R mE seq mi (idem i mi)
  exact ⟨x,(rel _ _).2 mx⟩

include mE seq in
theorem liftAt_restrict {i v x : M} (mi : r i D.stages) (mv : r v D.stages) (iv : D.le i v)
    (e : S.mul (D.res i v) (D.id i)=D.res i v) (mx : D.LiftAt k E q v x) :
    D.LiftAt k E q i (actionValue (S:=S) k E (D.res i v) x) := by
  let Q := mE.points k R
  have ms := D.res_mem _ mi _ mv iv
  exact ⟨Q.closed ms mx.1,(Q.mul_act ms (D.id_mem _ mi) mx.1).symm.trans (congrArg (fun s => Q.act s x) e),
    (seq.right.map_smul _ (ContractedMonoidRing.elem_mem k S ms) _ mx.1).trans
      ((congrArg (actionValue (S:=S) k B.fields (D.res i v)) mx.2.2).trans (D.delta_restrict k B mi mv iv))⟩

include mE seq in
theorem liftAt_difference (mK : RightModule h R.fields K) {i x y : M} (mi : r i D.stages)
    (mx : D.LiftAt k E q i x) (my : D.LiftAt k E q i y) :
    ∃! d, r d (K 0) ∧ actionValue (S:=S) k K (D.id i) d=d ∧ x=h.bin (E 2) (h.value j d) y := by
  obtain ⟨d,⟨md,eq⟩,unique⟩ := seq.difference mE (B.module R) mx.1 my.1 (mx.2.2.trans my.2.2.symm)
  let a := ContractedMonoidRing.elem k S (D.id i)
  have ma := ContractedMonoidRing.elem_mem k S (D.id_mem _ mi)
  have mJ := h.value_mem seq.left.func md
  have ad := h.bin_mem mK.smul_func ma md
  have e : x=h.bin (E 2) (h.value j (h.bin (K 3) a d)) y :=
    mx.2.1.symm.trans ((congrArg (h.bin (E 3) a) eq).trans ((mE.smul_add a ma _ mJ _ my.1).trans
      (congrArg₂ (h.bin (E 2)) (seq.left.map_smul a ma d md).symm my.2.1)))
  exact ⟨d,⟨md,unique _ ⟨ad,e⟩,eq⟩,fun t mt => unique _ ⟨mt.1,mt.2.2⟩⟩

include mE seq in
theorem liftAt_translate {i y d : M} (mi : r i D.stages) (my : D.LiftAt k E q i y) (md : r d (K 0))
    (fix : actionValue (S:=S) k K (D.id i) d=d) : D.LiftAt k E q i (h.bin (E 2) (h.value j d) y) := by
  have mj := h.value_mem seq.left.func md
  have ma := ContractedMonoidRing.elem_mem k S (D.id_mem _ mi)
  have jd := (seq.exact _ mj).2 ⟨d,md,rfl⟩
  exact ⟨h.bin_mem mE.add_func mj my.1,(mE.smul_add _ ma _ mj _ my.1).trans (congrArg₂ (h.bin (E 2))
    ((seq.left.map_smul _ ma _ md).symm.trans (congrArg (h.value j) fix)) my.2.1),
    (seq.right.map_add _ mj _ my.1).trans ((congrArg₂ (h.bin _) jd my.2.2).trans ((B.module R).zero_add _ (D.delta_mem k mi)))⟩

variable (N : NaturalNumbers h)
local notation "k₂" => TwoElementRing.coefficients N

/-- Compatible lifts of the inclusions give a section of q. -/
theorem section_of_lifts (U : P.Extension k₂) (A : ContractedMonoidRing.Algebra k₂ S)
    (mE : RightModule h A.fields E) {q : M} (hq : Linear h (A.fields 0) E U.fields q) {z : M}
    (Z : D.ModuleSection k₂ E z) (lift : ∀ i, r i D.stages → h.value q (h.value z i)=D.delta k₂ i) :
    ∃ f, Linear h (A.fields 0) U.fields E f ∧ ∀ x, r x (U.fields 0) → h.value q (h.value f x)=x := by
  obtain ⟨f,⟨lf,ev⟩,_⟩ := D.existsUnique_hom_of_section N U A mE Z
  have mU := U.module A
  have comp := lf.compose h mU hq
  have idL := Linear.identity h U.fields mU
  have eq := D.eq_of_evaluation N U A mU comp idL (by
    apply h.function_ext (D.section_of_hom k₂ U A mU comp).func (D.section_of_hom k₂ U A mU idL).func
    intro i mi
    rw [D.evalHom_value k₂ mi,D.evalHom_value k₂ mi,h.compose_value lf.func (D.delta_mem k₂ mi),h.identity_value (show r (D.delta k₂ i) (U.fields 0) from D.delta_mem k₂ mi)]
    exact (congrArg (h.value q) ((D.evalHom_value k₂ mi).symm.trans (congrArg (fun t => h.value t i) ev))).trans (lift _ mi))
  exact ⟨f,lf,fun x mx => (h.compose_value lf.func mx).symm.trans ((congrArg (fun t => h.value t x) eq).trans (h.identity_value mx))⟩

end
end Cotorsion.GBC.InternalModule.PointedRightAction.Presentation
