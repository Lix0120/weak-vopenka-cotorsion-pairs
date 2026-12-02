import WvpCpc.GBC.ForcingMaximum

namespace Cotorsion.GBC.ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

private def decisions := {v | let a := h.first (h.first v); let p := h.second (h.first v)
  let x := h.first (h.second v); let q := h.second (h.second v)
  P.Le q p ∧ P.ForcesMem x a q}

private theorem decisions_class : P.decisions ∈ classes := by
  let a := h.classMap_first.comp h h.classMap_first
  let p := h.classMap_first.comp h h.classMap_second
  let x := h.classMap_second.comp h h.classMap_first
  let q := h.classMap_second.comp h h.classMap_second
  exact h.class_conj ((q.pair h p).membership h (h.classMap_const _)) (P.forcesMem_class x a q)

/-- The name [a] for a subset of U below p. -/
def normalized (p U a : M) := h.classSection P.decisions_class (h.opair a p) (h.product (h.domain U) P.carrier)

theorem normalized_class {p U a : M → M} (cp : h.ClassMap p) (cU : h.ClassMap U) (ca : h.ClassMap a) :
    h.ClassMap (fun z => P.normalized (p z) (U z) (a z)) :=
  h.classMap_classSection P.decisions_class (ca.pair h cp) (h.classMap_product (cU.comp h h.classMap_domain) (h.classMap_const _))

theorem normalized_typed {p U a : M} : SubsetOf r (P.normalized p U a) (h.product (h.domain U) P.carrier) :=
  fun _ m => (h.mem_classSection P.decisions_class|>.1 m).1

theorem normalized_entries {p U a x q : M} :
    r (h.opair x q) (P.normalized p U a) ↔ (r x (h.domain U) ∧ r q P.carrier) ∧ P.Le q p ∧ P.ForcesMem x a q := by
  simp [normalized,h.mem_classSection,decisions,h.pair_mem_product]

theorem forces_normalized {p U a : M} (mp : r p P.carrier) (sub : P.ForcesSubset a U p) :
    P.ForcesEq a (P.normalized p U a) p := by
  apply (P.forcesEq_ext mp).2
  intro x q mq qp
  constructor
  · intro m s ms sq
    obtain ⟨t,mt,ts,y,v,e,_,_,xy⟩ := sub x q mq qp m s ms sq
    have tq := P.trans _ mt _ ms _ mq ts sq
    have tp := P.trans _ mt _ mq _ mp tq qp
    have yd := h.mem_domain.2 ⟨v,h.graphEntry_iff.2 e⟩
    have yes := P.forcesMem_congr mt xy (P.forcesEq_refl _ _ mt) (P.forcesMem_mono mq mt tq m)
    exact ⟨t,mt,ts,y,t,P.normalized_entries.2 ⟨⟨yd,mt⟩,tp,yes⟩,mt,P.refl _ mt,xy⟩
  · intro m
    apply P.forcesMem_of_dense
    intro s ms sq
    obtain ⟨t,mt,ts,y,v,e,mv,tv,xy⟩ := m s ms sq
    have ya := (P.normalized_entries.1 e).2.2
    exact ⟨t,mt,ts,P.forcesMem_congr mt (P.forcesEq_symm mt xy) (P.forcesEq_refl _ _ mt) (P.forcesMem_mono mv mt tv ya)⟩

theorem normalized_congr {p U a b : M} (mp : r p P.carrier) (eq : P.ForcesEq a b p) :
    P.normalized p U a=P.normalized p U b := by
  apply h.extensional
  intro z
  by_cases m : r z (h.product (h.domain U) P.carrier)
  · obtain ⟨x,_,q,mq,rfl⟩ := h.mem_product.1 m
    rw [P.normalized_entries,P.normalized_entries]
    apply and_congr_right
    intro _
    exact and_congr_right fun qp => (P.forcesEq_ext mp).1 eq x q mq qp
  · exact iff_of_false (fun e => m (P.normalized_typed _ e)) (fun e => m (P.normalized_typed _ e))

theorem normalized_eq_iff {p U a b : M} (mp : r p P.carrier) (sa : P.ForcesSubset a U p) (sb : P.ForcesSubset b U p) :
    P.normalized p U a=P.normalized p U b ↔ P.ForcesEq a b p := by
  refine ⟨fun e => ?_,P.normalized_congr mp⟩
  have nb := P.forces_normalized mp sb
  rw [← e] at nb
  exact P.forcesEq_trans mp (P.forces_normalized mp sa) (P.forcesEq_symm mp nb)

end
end Cotorsion.GBC.ForcingOrder
