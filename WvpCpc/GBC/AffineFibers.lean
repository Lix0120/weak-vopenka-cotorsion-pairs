import WvpCpc.GBC.GraphModuleEvaluation
import WvpCpc.GBC.UniqueLifts

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (N : NaturalNumbers h)
noncomputable section
private abbrev source := Presheaf.injections (h:=h) H gH
private abbrev alg := twoElementAlgebra N I S
private abbrev lin := Presheaf.linearization N (source (h:=h) gH) I S

def inclusionDelta (U : M) := FreeModule.basis (TwoElementRing.coefficients N) ((source (h:=h) gH).basis S) (D.inclusionKey U)

theorem inclusionDelta_class : h.ClassMap (D.inclusionDelta gH N) :=
  FreeModule.basis_class (TwoElementRing.coefficients N) (h.classMap_const _) (D.rep_class.pair h D.inc_class)

include sub in
theorem inclusionDelta_mem {U : M} (hu : r U (smallSubsets h H I)) : r (D.inclusionDelta gH N U) ((lin (I:=I) (S:=S) gH N).fields 0) :=
  FreeModule.basis_mem _ (D.inclusionKey_mem sub gH hu)

include sub in
theorem inclusionDelta_eq {U : M} (hu : r U (smallSubsets h H I)) :
    ((source (h:=h) gH).pointed I S).elem (TwoElementRing.coefficients N) (D.inclusionKey U) = D.inclusionDelta gH N U :=
  if_neg ((((source (h:=h) gH).pointed I S).nonzero _).1 (D.inclusionKey_mem sub gH hu)).2

include sub in
theorem delta_fixed {U : M} (hu : r U (smallSubsets h H I)) :
    restrictVector (I:=I) (S:=S) (X:=(lin (I:=I) (S:=S) gH N).fields) N (D.identityArrow U) (D.inclusionDelta gH N U)=D.inclusionDelta gH N U := by
  let A := D.stage_presentation sub gH
  let P := (source (h:=h) gH).pointed I S
  rw [← D.inclusionDelta_eq sub gH N hu]
  exact ((lin (I:=I) (S:=S) gH N).actValue_generator _ (A.id_mem _ hu) ((P.nonzero _).1 (A.inc_basis _ hu)).1).trans
    (congrArg (P.elem (TwoElementRing.coefficients N)) (A.fixed _ hu))

include sub in
theorem delta_restrict {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    restrictVector (I:=I) (S:=S) (X:=(lin (I:=I) (S:=S) gH N).fields) N (D.restrictionArrow U V) (D.inclusionDelta gH N V)=D.inclusionDelta gH N U := by
  let A := D.stage_presentation sub gH
  let P := (source (h:=h) gH).pointed I S
  rw [← D.inclusionDelta_eq sub gH N hu,← D.inclusionDelta_eq sub gH N hv]
  exact ((lin (I:=I) (S:=S) gH N).actValue_generator _ (A.res_mem _ hu _ hv uv) ((P.nonzero _).1 (A.inc_basis _ hv)).1).trans
    (congrArg (P.elem (TwoElementRing.coefficients N)) (A.res_inc _ hu _ hv uv))

include sub gH in
theorem restriction_mul_identity {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    Basis.mul h (D.restrictionArrow U V) (D.identityArrow U) = D.restrictionArrow U V := by
  let t := tag h (D.rep U) (D.rep V) (D.factor V (D.inc U))
  have iu := (D.chart _ hu).member
  have iv := (D.chart _ hv).member
  have ci := D.inc_inj sub gH hu
  have ij := D.factor_inj sub (D.rep_graph sub hu) hv ci ((D.chart _ hu).range_eq.symm ▸ uv)
  have tm : r t (arrows h I) := (tag_mem h).2 ⟨sub _ iu,sub _ iv,((mem_graphInjections h).1 ij).1⟩
  change Basis.mul h (Basis.ofArrow h t) (Basis.ofArrow h (identity h (D.rep U))) = Basis.ofArrow h t
  have src : BoundedGraph.source h t=D.rep U := source_tag h ..
  rw [←src,Basis.mul_arrows,if_pos (by simp [identity]),id_comp h tm]

theorem restriction_self {U : M} (hu : r U (smallSubsets h H I)) : D.restrictionArrow U U = D.identityArrow U := by
  exact congrArg (fun a => Basis.ofArrow h (tag h (D.rep U) (D.rep U) a)) (D.factor_identity hu)

variable {E K : Fields M} {j q : M}

/-- A lift of δᵢ in the corner of the middle module. -/
def InFiber (E : Fields M) (q U x : M) := r x (E 0) ∧
  restrictVector (I:=I) (S:=S) (X:=E) N (D.identityArrow U) x=x ∧ h.value q x=D.inclusionDelta gH N U

private theorem fiber_class (E : Fields M) (q : M) :
    {p | D.InFiber gH N E q (h.first p) (h.second p)} ∈ classes := by
  have cu := h.classMap_first.comp h D.rep_class
  have ci := (cu.pair h (cu.pair h ((cu.comp h h.classMap_first).comp h h.classMap_identity))).comp h (Basis.ofArrow_class h)
  have cr := ((h.classMap_const (E 3)).apply h (ci.comp h (ContractedMonoidRing.elem_class (TwoElementRing.coefficients N) (injectiveMonoid h I S)))).apply h h.classMap_second
  exact h.class_conj (h.classMap_second.membership h (h.classMap_const (E 0))) (h.class_conj (cr.equalizer h h.classMap_second)
    (((h.classMap_const q).apply h h.classMap_second).equalizer h (h.classMap_first.comp h (D.inclusionDelta_class gH N))))

def fiber (E : Fields M) (q U : M) := h.classSection (D.fiber_class gH N E q) U (E 0)

theorem mem_fiber {U x : M} : r x (D.fiber gH N E q U) ↔ D.InFiber gH N E q U x := by
  rw [fiber,h.mem_classSection]
  simp only [Set.mem_setOf_eq,h.first_pair,h.second_pair]
  exact ⟨And.right,fun m => ⟨m.1,m⟩⟩

theorem fibers_class (E : Fields M) (q : M) : h.ClassMap (D.fiber gH N E q) :=
  h.classMap_classSection (D.fiber_class gH N E q) h.classMap_id (h.classMap_const _)

variable (mE : RightModule h (alg (I:=I) (S:=S) N).fields E)
variable (seq : ExactSequence h ((alg (I:=I) (S:=S) N).fields 0) K E (lin (I:=I) (S:=S) gH N).fields j q)

include sub mE seq in
theorem fiber_nonempty {U : M} (hu : r U (smallSubsets h H I)) : ∃ x, r x (D.fiber gH N E q U) := by
  let Q := mE.points (TwoElementRing.coefficients N) (alg (I:=I) (S:=S) N)
  let A := D.stage_presentation sub gH
  have iu := A.id_mem U hu
  obtain ⟨y,hy,ey⟩ := seq.surjective _ (D.inclusionDelta_mem sub gH N hu)
  have mul := D.restriction_mul_identity sub gH hu hu (fun _ m => m)
  rw [D.restriction_self hu] at mul
  refine ⟨Q.act (D.identityArrow U) y,(D.mem_fiber gH N).2 ⟨Q.closed iu hy,?_,?_⟩⟩
  · exact (Q.mul_act iu iu hy).symm.trans (congrArg (fun s => Q.act s y) mul)
  · exact (seq.right.map_smul _ (ContractedMonoidRing.elem_mem _ _ iu) _ hy).trans
      ((congrArg (restrictVector (I:=I) (S:=S) (X:=(lin (I:=I) (S:=S) gH N).fields) N (D.identityArrow U)) ey).trans (D.delta_fixed sub gH N hu))

include sub mE seq in
theorem fiber_restrict {U V x : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V)
    (m : r x (D.fiber gH N E q V)) : r (restrictVector (I:=I) (S:=S) (X:=E) N (D.restrictionArrow U V) x) (D.fiber gH N E q U) := by
  let Q := mE.points (TwoElementRing.coefficients N) (alg (I:=I) (S:=S) N)
  let A := D.stage_presentation sub gH
  have ij := A.res_mem U hu V hv uv
  have mx := ((D.mem_fiber gH N).1 m).1
  refine (D.mem_fiber gH N).2 ⟨Q.closed ij mx,?_,?_⟩
  · exact (Q.mul_act ij (A.id_mem U hu) mx).symm.trans (congrArg (fun s => Q.act s x) (D.restriction_mul_identity sub gH hu hv uv))
  · exact (seq.right.map_smul _ (ContractedMonoidRing.elem_mem _ _ ij) _ mx).trans
      ((congrArg (restrictVector (I:=I) (S:=S) (X:=(lin (I:=I) (S:=S) gH N).fields) N (D.restrictionArrow U V)) ((D.mem_fiber gH N).1 m).2.2).trans (D.delta_restrict sub gH N hu hv uv))

include sub mE seq in
/-- Two lifts in one corner differ by a unique element of the corresponding kernel corner. -/
theorem fiber_difference (mK : RightModule h (alg (I:=I) (S:=S) N).fields K) {U x y : M}
    (hu : r U (smallSubsets h H I)) (mx : r x (D.fiber gH N E q U)) (my : r y (D.fiber gH N E q U)) :
    ∃! d, r d (K 0) ∧ restrictVector (I:=I) (S:=S) (X:=K) N (D.identityArrow U) d=d ∧ x=h.bin (E 2) (h.value j d) y := by
  have xx := (D.mem_fiber gH N).1 mx
  have yy := (D.mem_fiber gH N).1 my
  have mL := (lin (I:=I) (S:=S) gH N).module (alg (I:=I) (S:=S) N)
  obtain ⟨d,⟨md,eqn⟩,unique⟩ := seq.difference mE mL xx.1 yy.1 (xx.2.2.trans yy.2.2.symm)
  let a := ContractedMonoidRing.elem (TwoElementRing.coefficients N) (injectiveMonoid h I S) (D.identityArrow U)
  have ma := ContractedMonoidRing.elem_mem (TwoElementRing.coefficients N) (injectiveMonoid h I S) ((D.stage_presentation sub gH).id_mem _ hu)
  have ad := h.bin_mem mK.smul_func ma md
  have mJ := h.value_mem seq.left.func md
  have E : x=h.bin (E 2) (h.value j (h.bin (K 3) a d)) y :=
    xx.2.1.symm.trans ((congrArg (h.bin (E 3) a) eqn).trans ((mE.smul_add a ma _ mJ _ yy.1).trans
      (congrArg₂ (h.bin (E 2)) (seq.left.map_smul a ma d md).symm yy.2.1)))
  exact ⟨d,⟨md,unique _ ⟨ad,E⟩,eqn⟩,fun t ht => unique _ ⟨ht.1,ht.2.2⟩⟩

include sub mE seq in
theorem fiber_translate {U y d : M}
    (hu : r U (smallSubsets h H I)) (my : r y (D.fiber gH N E q U)) (md : r d (K 0))
    (fixed : restrictVector (I:=I) (S:=S) (X:=K) N (D.identityArrow U) d=d) :
    r (h.bin (E 2) (h.value j d) y) (D.fiber gH N E q U) := by
  have yy := (D.mem_fiber gH N).1 my
  have mJ := h.value_mem seq.left.func md
  have ma := ContractedMonoidRing.elem_mem (TwoElementRing.coefficients N) (injectiveMonoid h I S) ((D.stage_presentation sub gH).id_mem _ hu)
  have mL := (lin (I:=I) (S:=S) gH N).module (alg (I:=I) (S:=S) N)
  have jd := (seq.exact _ mJ).2 ⟨d,md,rfl⟩
  refine (D.mem_fiber gH N).2 ⟨h.bin_mem mE.add_func mJ yy.1,?_,?_⟩
  · exact (mE.smul_add _ ma _ mJ _ yy.1).trans (congrArg₂ (h.bin (E 2))
      ((seq.left.map_smul _ ma _ md).symm.trans (congrArg (h.value j) fixed)) yy.2.1)
  · exact (seq.right.map_add _ mJ _ yy.1).trans ((congrArg₂ (h.bin _ ) jd yy.2.2).trans
      (mL.zero_add _ (D.inclusionDelta_mem sub gH N hu)))

end
end Cotorsion.GBC.BoundedGraph.Charts
