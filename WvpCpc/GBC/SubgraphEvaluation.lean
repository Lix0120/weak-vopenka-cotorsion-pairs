import WvpCpc.GBC.SubgraphFactorization
import WvpCpc.GBC.MaterialEvaluation

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule PointedRightAction
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
noncomputable section
open scoped Classical

private def gen (B C a : M) := Basis.ofArrow h (tag h B C a)

private theorem gen_class {B C a : M → M} (b : h.ClassMap B) (c : h.ClassMap C) (f : h.ClassMap a) :
    h.ClassMap (fun z => gen (h:=h) (B z) (C z) (a z)) := (b.pair h (c.pair h f)).comp h (Basis.ofArrow_class h)

include sub in
private theorem gen_mem {B C a : M} (bb : r B S) (cc : r C S) (af : r a (graphInjections h B C)) :
    r (gen (h:=h) B C a) (injectiveCarrier h I S) := by
  apply (mem_injectiveCarrier h).2 ∘ Or.inr ∘ (mem_injectiveBasis h).2 ∘ Or.inr
  exact ⟨_,(mem_injectiveArrows h).2 ⟨(tag_mem h).2 ⟨sub _ bb,sub _ cc,((mem_graphInjections h).1 af).1⟩,
    by simpa only [source_tag] using bb,by simpa only [target_tag] using cc,by simpa only [source_tag,target_tag,arrow_tag] using af⟩,rfl⟩

private theorem cases_gen {s : M} (hs : r s (injectiveCarrier h I S)) :
    s=Basis.zero h ∨ s=Basis.one h ∨ ∃ B, r B S ∧ ∃ C, r C S ∧ ∃ a, r a (graphInjections h B C) ∧ s=gen (h:=h) B C a := by
  rcases (mem_injectiveCarrier h).1 hs with e|m
  · exact Or.inl e
  rcases (mem_injectiveBasis h).1 m with e|⟨t,ht,rfl⟩
  · exact Or.inr (Or.inl e)
  obtain ⟨tA,Bm,Cm,af⟩ := (mem_injectiveArrows h).1 ht
  obtain ⟨B,_,C,_,a,_,rfl⟩ := (mem_arrows h).1 tA
  simp only [source_tag,target_tag,arrow_tag] at Bm Cm af
  exact Or.inr (Or.inr ⟨B,Bm,C,Cm,a,af,rfl⟩)

private theorem gen_mul (A B C E a b : M) :
    Basis.mul h (gen (h:=h) C E b) (gen (h:=h) A B a) = if B=C then gen (h:=h) A E (h.compose a b) else Basis.zero h := by
  simp only [gen,Basis.mul_arrows,comp,source_tag,target_tag,arrow_tag]

private theorem gen_act (B C K a f : M) : (Presheaf.injections (h:=h) H gH).act (gen (h:=h) B C a) (h.opair K f) =
    if C=K then h.opair B (h.compose a f) else h.emptySet := by
  simp only [gen,Presheaf.act_arrow,source_tag,target_tag,arrow_tag,Presheaf.injections]

def inclusionKey (U : M) := h.opair (D.rep U) (D.inc U)
def identityArrow (U : M) := gen (h:=h) (D.rep U) (D.rep U) (h.identity (h.first (D.rep U)))
def restrictionArrow (U V : M) := gen (h:=h) (D.rep U) (D.rep V) (D.factor V (D.inc U))
def imageKey (x : M) := h.range (h.second x)
def factorArrow (x : M) := gen (h:=h) (h.first x) (D.rep (imageKey (h:=h) x)) (D.factor (imageKey (h:=h) x) (h.second x))

include sub gH in
theorem inclusionKey_mem {U : M} (hu : r U (smallSubsets h H I)) :
    r (D.inclusionKey U) ((Presheaf.injections (h:=h) H gH).basis S) :=
  (Presheaf.mem_basis _).2 ⟨_,(D.chart _ hu).member,_,D.inc_inj sub gH hu,rfl⟩

private theorem pair_ne_empty (x y : M) : h.opair x y≠h.emptySet := by
  intro e
  apply h.not_mem_empty (h.upair x x)
  rw [←e]
  exact h.mem_upair.2 (Or.inl rfl)

def stage_presentation (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) :
    PointedRightAction.Presentation ((Presheaf.injections (h:=h) H gH).pointed I S) := by
  let G := Presheaf.injections (h:=h) H gH
  refine ⟨smallSubsets h H I,SubsetOf r,D.inclusionKey,D.rep_class.pair h D.inc_class,
    fun _ hu => D.inclusionKey_mem sub gH hu,D.identityArrow,?_,?_,D.restrictionArrow,?_,?_,imageKey,
    h.classMap_second.comp h h.classMap_range,?_,D.factorArrow,?_,?_,?_,?_,?_,?_,?_⟩
  · intro U hu
    exact gen_mem sub (D.chart _ hu).member (D.chart _ hu).member (graphInjection_id h (D.rep_graph sub hu))
  · intro U hu
    change G.act _ _ = _
    rw [identityArrow,inclusionKey,gen_act gH,if_pos rfl]
    exact congrArg (h.opair _) (G.id (D.rep_graph sub hu) (D.inc_inj sub gH hu))
  · intro U hu V hv uv
    apply gen_mem sub (D.chart _ hu).member (D.chart _ hv).member
    exact D.factor_inj sub (D.rep_graph sub hu) hv (D.inc_inj sub gH hu) ((D.chart _ hu).range_eq.symm ▸ uv)
  · intro U hu V hv uv
    change G.act _ _ = _
    rw [restrictionArrow,inclusionKey,gen_act gH,if_pos rfl]
    exact congrArg (h.opair _) (D.factor_expand hv (D.inc_inj sub gH hu) ((D.chart _ hu).range_eq.symm ▸ uv))
  · intro x hx
    obtain ⟨C,hC,f,hf,rfl⟩ := G.mem_basis.1 hx
    simpa only [imageKey,h.second_pair] using range_small h (sub _ hC) hf
  · let ci := h.classMap_second.comp h h.classMap_range
    exact gen_class h.classMap_first (ci.comp h D.rep_class) (D.factor_class ci h.classMap_second)
  · intro x hx
    obtain ⟨C,hC,f,hf,rfl⟩ := G.mem_basis.1 hx
    have d := range_small h (sub _ hC) hf
    simp only [factorArrow,imageKey,h.first_pair,h.second_pair]
    exact gen_mem sub hC (D.chart _ d).member (D.factor_inj sub ((mem_objects h).1 (sub _ hC)).2 d hf (fun _ m => m))
  · intro x hx
    obtain ⟨C,hC,f,hf,rfl⟩ := G.mem_basis.1 hx
    change G.act _ _ = _
    simp only [G,factorArrow,imageKey,inclusionKey,h.first_pair,h.second_pair,gen_act gH,ite_true]
    exact congrArg (h.opair C) (D.factor_expand (range_small h (sub _ hC) hf) hf (fun _ m => m))
  · intro U hu
    simpa only [imageKey,inclusionKey,h.second_pair] using (D.chart _ hu).range_eq
  · intro U hu
    simp only [factorArrow,imageKey,identityArrow,inclusionKey,h.first_pair,h.second_pair,(D.chart _ hu).range_eq,D.factor_identity hu]
  · intro s hs x hx eqn
    obtain ⟨C,hC,f,hf,rfl⟩ := G.mem_basis.1 hx
    change G.act s (h.opair C f)=h.emptySet at eqn
    change Basis.mul h _ s=Basis.zero h
    rcases cases_gen hs with rfl|rfl|⟨B,_,K,_,a,_,rfl⟩
    · exact Basis.mul_zero h _
    · exact (pair_ne_empty C f ((G.act_one _).symm.trans eqn)).elim
    · rw [gen_act gH] at eqn
      have nc : K≠C := fun e => pair_ne_empty _ _ ((if_pos e).symm.trans eqn)
      simp only [factorArrow,imageKey,h.first_pair,h.second_pair,gen_mul,if_neg nc]
  · intro s hs x hx ne
    obtain ⟨C,hC,f,hf,rfl⟩ := G.mem_basis.1 hx
    change G.act s (h.opair C f)≠h.emptySet at ne
    change SubsetOf r (imageKey (G.act s (h.opair C f))) (imageKey (h.opair C f)) ∧
      Basis.mul h _ s = Basis.mul h (D.restrictionArrow (imageKey (G.act s (h.opair C f))) (imageKey (h.opair C f))) (D.factorArrow (G.act s (h.opair C f)))
    rcases cases_gen hs with rfl|rfl|⟨B,hB,K,_,a,af,rfl⟩
    · exact (ne (G.zero_act _)).elim
    · have hu := range_small h (sub _ hC) hf
      simp only [G.act_one,Basis.mul_one,imageKey,h.second_pair,restrictionArrow,factorArrow,h.first_pair,gen_mul,ite_true,D.factor_identity hu]
      refine ⟨fun _ m => m,?_⟩
      have F := ((mem_graphInjections h).1 (D.factor_inj sub ((mem_objects h).1 (sub _ hC)).2 hu hf (fun _ m => m))).2.func
      apply congrArg (gen (h:=h) C _)
      exact (h.function_ext (h.compose_function F (h.identity_function _)) F (fun x hx => by rw [h.compose_value F hx,h.identity_value (h.value_mem F hx)])).symm
    · by_cases kc : K=C
      · subst K
        simp only [G,gen_act gH,ite_true,imageKey,factorArrow,restrictionArrow,h.first_pair,h.second_pair,gen_mul]
        exact ⟨range_comp_subset (h:=h) ((mem_graphInjections h).1 af).2.func ((mem_graphInjections h).1 hf).2.func,
          congrArg (gen (h:=h) B _) (D.factor_comp sub gH hC hB af hf)⟩
      · exact (ne ((gen_act gH B K C a f).trans (if_neg kc))).elim

/-- The evaluation isomorphism of §2, for every linearized presheaf, in an arbitrary GBC model. -/
def evaluationEquiv (N : NaturalNumbers h) (F : Presheaf h) :
    {g // Linear h ((twoElementAlgebra N I S).fields 0) (Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S).fields
      (Presheaf.linearization N F I S).fields g} ≃
      {z // (D.stage_presentation sub gH).Section (TwoElementRing.coefficients N) (Presheaf.linearization N F I S) z} :=
  (D.stage_presentation sub gH).homEquiv (TwoElementRing.coefficients N) _ (twoElementAlgebra N I S) _

def Compatible (N : NaturalNumbers h) (F : Presheaf h) (z : M) :=
  let X := Presheaf.linearization N F I S
  IsFunction r (smallSubsets h H I) (X.fields 0) z ∧
    (∀ U, r U (smallSubsets h H I) → X.actValue (TwoElementRing.coefficients N) (D.identityArrow U) (h.value z U)=h.value z U) ∧
    ∀ U, r U (smallSubsets h H I) → ∀ V, r V (smallSubsets h H I) → SubsetOf r U V →
      X.actValue (TwoElementRing.coefficients N) (D.restrictionArrow U V) (h.value z V)=h.value z U

theorem compatible_iff_section (N : NaturalNumbers h) (F : Presheaf h) {z : M} :
    D.Compatible N F z ↔ (D.stage_presentation sub gH).Section (TwoElementRing.coefficients N) (Presheaf.linearization N F I S) z :=
  ⟨fun ⟨ff,fix,res⟩ => ⟨ff,fix,res⟩,fun s => ⟨s.func,s.fixed,s.restrict⟩⟩

include sub in
/-- The coded bijection sends φ to the family (φ(δᵢ)) of its values on the inclusions. -/
theorem evaluation (N : NaturalNumbers h) (F : Presheaf h) :
    let R := (twoElementAlgebra N I S).fields 0
    let G := Presheaf.injections (h:=h) H gH
    let L := Presheaf.linearization N G I S
    let X := Presheaf.linearization N F I S
    ∃ Z e, (∀ z, r z Z ↔ D.Compatible N F z) ∧
      Injection h (homs (h:=h) R L.fields X.fields) Z e ∧ Surjection h (homs (h:=h) R L.fields X.fields) Z e ∧
      ∀ f, Linear h R L.fields X.fields f → ∀ U, r U (smallSubsets h H I) →
        h.value (h.value e f) U = h.value f (FreeModule.basis (TwoElementRing.coefficients N) (G.basis S) (D.inclusionKey U)) := by
  let G := Presheaf.injections (h:=h) H gH
  let P := G.pointed I S
  let A := D.stage_presentation sub gH
  obtain ⟨Z,e,mem,inj,sur,ev⟩ := A.internal_evaluation (TwoElementRing.coefficients N) (Presheaf.linearization N G I S)
    (Presheaf.linearization N F I S) (twoElementAlgebra N I S)
  refine ⟨Z,e,fun z => (mem z).trans (D.compatible_iff_section sub gH N F).symm,inj,sur,fun f hf U hu => ?_⟩
  exact (ev _ hf U hu).trans (congrArg (h.value f) (if_neg ((P.nonzero _).1 (D.inclusionKey_mem sub gH hu)).2))

end
end Cotorsion.GBC.BoundedGraph.Charts
