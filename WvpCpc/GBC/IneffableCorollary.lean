import WvpCpc.GBC.IneffableHomName
import WvpCpc.GBC.IneffableHomDecisionBridge
import WvpCpc.GBC.IneffableIList

namespace Cotorsion.GBC
open Wilson Ineffable RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Corollary 3.2. For each I-list and ordinal θ, some completely
ineffable κ > θ has a completely ineffable agreement set in κ. -/
theorem MaterialIneffable.reflects_class_list (N : NaturalNumbers h) (gw : GenericWVP N) {θ : M} (ot : OrdinalIn r θ)
    {U : M → M} (cu : h.ClassMap U) (below : ∀ ξ, ξ ∈ MaterialIneffable.I N → SubsetOf r (U ξ) ξ) :
    ∃ κ, r θ κ ∧ κ ∈ MaterialIneffable.I N ∧ MaterialIneffable.CompletelyIneffable N κ (MaterialIneffable.agreement N cu κ) := by
  let θ' := h.ordinalBound (h.upair θ N.set)
  have ot' : OrdinalIn r θ' := h.ordinalBound_ordinal _
  have tt : r θ θ' := h.lt_ordinalBound ot (h.mem_upair.2 (Or.inl rfl))
  have wt : r N.set θ' := h.lt_ordinalBound N.ordinal (h.mem_upair.2 (Or.inr rfl))
  let d : Ineffable.Data h := ⟨MaterialIneffable.I N,MaterialIneffable.I_mem_classes N,
    MaterialIneffable.extendList N (U:=U),MaterialIneffable.extendList_class N cu⟩
  obtain ⟨a,b,oa,ob,_,ab,P,f,u,p,x,y,dec,ne⟩ := d.noncanonical N gw ot'
  have oA := h.successor_ordinal ob
  have oB := h.successor_ordinal oa
  have ba := Ineffable.Data.successor_subset (h:=h) ob ab
  obtain ⟨κ,⟨c⟩⟩ := Ineffable.Data.critical_of_decision u oA oB ba dec ne
  have tk := Ineffable.Data.above_of_critical u oA c ot'
  refine ⟨κ,c.ordinal.1 _ tk _ tt,?_⟩
  exact Ineffable.Decisions.reflects_I_list c N cu below oA (c.ordinal.1 _ tk _ wt)
    (fun i => d.mem_markedSet (A:=h.successor b) (x:=i)) (fun i => d.mem_markedSet (A:=h.successor a) (x:=i))
    (fun _ => Ineffable.Data.force_marked u) (fun _ => Ineffable.Data.force_listOf u oA)

/-- Corollary 3.2 for a class list with domain I. -/
theorem corollary_3_2 (N : NaturalNumbers h) (gw : GenericWVP N) {θ : M} (ot : OrdinalIn r θ)
    (U : MaterialIneffable.I N → M) (cu : MaterialIneffable.listGraph U ∈ classes)
    (below : ∀ ξ, SubsetOf r (U ξ) ξ.val) :
    ∃ κ, r θ κ ∧ ∃ hk : κ ∈ MaterialIneffable.I N, ∃ S,
      (∀ ξ, r ξ S ↔ r ξ κ ∧ ∃ hi : ξ ∈ MaterialIneffable.I N, U ⟨ξ,hi⟩=h.interSet (U ⟨κ,hk⟩) ξ) ∧
      MaterialIneffable.CompletelyIneffable N κ S := by
  have cv := MaterialIneffable.listGraph_classValue cu
  obtain ⟨κ,tk,hk,complete⟩ := MaterialIneffable.reflects_class_list N gw ot cv (fun i hi =>
    MaterialIneffable.listGraph_value (U:=U) hi ▸ below ⟨i,hi⟩)
  refine ⟨κ,tk,hk,_,fun ξ => ?_,complete⟩
  rw [MaterialIneffable.mem_agreement N cv,MaterialIneffable.listGraph_value hk]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨hi,eq⟩ => ⟨hi, (MaterialIneffable.listGraph_value hi).symm.trans eq⟩,
    fun ⟨hi,eq⟩ => ⟨hi,(MaterialIneffable.listGraph_value hi).trans eq⟩⟩

/-- Corollary 3.2 under CPC, by Theorem 3.1. -/
theorem corollary_3_2_of_cpc (N : NaturalNumbers h) (cpc : SatisfiesCPC r classes) {θ : M} (ot : OrdinalIn r θ)
    (U : MaterialIneffable.I N → M) (cu : MaterialIneffable.listGraph U ∈ classes)
    (below : ∀ ξ, SubsetOf r (U ξ) ξ.val) :
    ∃ κ, r θ κ ∧ ∃ hk : κ ∈ MaterialIneffable.I N, ∃ S,
      (∀ ξ, r ξ S ↔ r ξ κ ∧ ∃ hi : ξ ∈ MaterialIneffable.I N, U ⟨ξ,hi⟩=h.interSet (U ⟨κ,hk⟩) ξ) ∧
      MaterialIneffable.CompletelyIneffable N κ S :=
  corollary_3_2 N (theorem_3_1 N cpc) ot U cu below

end
end Cotorsion.GBC
