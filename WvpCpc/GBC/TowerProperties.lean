import WvpCpc.GBC.TowerInduction

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
theorem union_successor {a : M} (ha : OrdinalIn r a) : h.unionSet (h.successor a) = a := by
  apply h.extensional
  intro x
  rw [h.mem_unionSet]
  constructor
  · rintro ⟨z,hz,hx⟩
    rcases (h.mem_successor _ _).1 hz with rfl | e
    · exact hx
    · exact ha.1 _ e _ hx
  · exact fun hx => ⟨a,(h.mem_successor _ _).2 (Or.inl rfl),hx⟩

theorem successor_ne_empty (a : M) : h.successor a ≠ h.emptySet := fun e =>
  h.not_mem_empty a (e ▸ (h.mem_successor _ _).2 (Or.inl rfl))

end Model

namespace InternalModule.Diagram
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
noncomputable section

def towerObject (h : Model r classes) (G : Set M) (a : M) := readFields h (h.first (h.classValue G a))
def towerRow (h : Model r classes) (G : Set M) (a : M) := h.second (h.classValue G a)
def towerMap (h : Model r classes) (G : Set M) (i j : M) := h.value (towerRow h G j) i

namespace IsRecursion
variable (T : IsRecursion c hc X₀ G)
include T

theorem nodeMap_class : h.ClassMap (h.classValue G) := by
  apply h.classMap_classValue T.class_mem
  intro a x y hx hy
  obtain ⟨p,hp,ep⟩ := hx
  obtain ⟨b,z,ob,ez⟩ := T.indexed p hp
  obtain ⟨e,_⟩ := h.opair_inj ((h.ordered_iff.1 ep).symm.trans (h.ordered_iff.1 ez))
  exact (T.stages a (e ▸ ob)).1.unique ⟨p,hp,ep⟩ hy

theorem bonding_class : h.ClassMap (fun p => towerMap h G (h.first p) (h.second p)) :=
  Model.ClassMap.apply h ((h.classMap_second.comp h T.nodeMap_class).comp h h.classMap_second) h.classMap_first

theorem node_value {a : M} (ha : OrdinalIn r a) {X : Fields M} {F : M} (e : Rel r G a (node h X F)) :
    towerObject h G a = X ∧ towerRow h G a = F := by
  have ep := (T.stages a ha).1.unique (h.classValue_rel ⟨_,e⟩) e
  simp [towerObject,towerRow,ep,node]

theorem node_rel (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) :
    Rel r G a (node h (towerObject h G a) (towerRow h G a)) := by
  obtain ⟨X,F,ev,_,_⟩ := T.goodStages hX a ha
  obtain ⟨ex,ef⟩ := T.node_value ha ev
  exact ex ▸ ef ▸ ev

theorem module (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) : RightModule h R (towerObject h G a) :=
  (T.good_at ha (T.goodStages hX a ha) (T.node_rel hX ha)).1

theorem linear (hX : RightModule h R X₀) {a b : M} (hb : OrdinalIn r b) (e : r a b) :
    Linear h (R 0) (towerObject h G b) (towerObject h G a) (towerMap h G a b) :=
  ((T.good_at hb (T.goodStages hX b hb) (T.node_rel hX hb)).2 a e _ _ (T.node_rel hX (Model.ordinal_mem hb e))).1

theorem commutes (hX : RightModule h R X₀) {a b d x : M} (hd : OrdinalIn r d) (bd : r b d) (ab : r a b)
    (hx : r x (towerObject h G d 0)) :
    h.value (towerMap h G a b) (h.value (towerMap h G b d) x) = h.value (towerMap h G a d) x :=
  ((T.good_at hd (T.goodStages hX d hd) (T.node_rel hX hd)).2 b bd _ _ (T.node_rel hX (Model.ordinal_mem hd bd))).2 a ab x hx

theorem base : towerObject h G h.emptySet = X₀ := by
  obtain ⟨_,s,hs,ev⟩ := T.stages h.emptySet h.empty_ordinal
  have d := h.initial_domain hs (fun i hi => (h.not_mem_empty i hi).elim)
  exact (T.node_value h.empty_ordinal ((ev _).2 (by simp [Choices.step,d]) : Rel r G h.emptySet (node h X₀ h.emptySet))).1

theorem successor_exact (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) (outside : InternalModule.code h (towerObject h G a) ∉ C 0) :
    ∃ K : Fields M, ∃ j, IsModule h C R K ∧ InternalModule.code h K ∈ C 1 ∧
      ShortExact h C R K (towerObject h G (h.successor a)) (towerObject h G a) j (towerMap h G a (h.successor a)) ∧
      ¬ HasSection h C R (towerObject h G (h.successor a)) (towerObject h G a) (towerMap h G a (h.successor a)) := by
  let b := h.successor a
  have hb := h.successor_ordinal ha
  obtain ⟨_,s,hs,ev⟩ := T.stages b hb
  have dom := h.initial_domain hs (fun i hi => (T.stages i (Model.ordinal_mem hb hi)).1.exists)
  have pr : Choices.prior h s = a := by rw [Choices.prior,dom,h.union_successor ha]
  have ab : r a b := (h.mem_successor _ _).2 (Or.inl rfl)
  have old := h.initial_value hs ab (T.node_rel hX ha) (T.stages a ha).1
  have spec : Choices.previousObject h s = InternalModule.code h (towerObject h G a) := by simp [Choices.previousObject,Choices.previousNode,pr,old,node]
  obtain ⟨K,Y,j,ey,hK,_,bk,sh,ns⟩ := c.next_of_outside spec ((isModule_iff_rightModule h C R _).2 (T.module hX ha)) outside
  have eqv : c.successorNode hc s = node h Y (h.second (c.successorNode hc s)) := by simp [Choices.successorNode,node,ey]
  have new : Rel r G b (node h Y (h.second (c.successorNode hc s))) := (ev _).2 (by
    have nz : h.domain s ≠ h.emptySet := fun ee => h.successor_ne_empty a (dom.symm.trans ee)
    have su : h.successor (Choices.prior h s) = h.domain s := (congrArg h.successor pr).trans dom.symm
    rw [Choices.step,if_neg nz,if_pos su]
    exact eqv.symm)
  obtain ⟨ex,ef⟩ := T.node_value hb new
  have arrow : towerMap h G a b = c.nextArrow s := by
    rw [towerMap,ef,(c.successor_value hc s).2 a (dom ▸ ab),pr,if_pos rfl]
  exact ⟨K,j,hK,bk,ex ▸ arrow ▸ sh,ex ▸ arrow ▸ ns⟩

/-- At every nonzero limit ordinal the projection family satisfies the internal linear universal property. -/
theorem continuous (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) (ne : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a) :
    ∃ s, (∀ z, r z s ↔ z ∈ G ∧ InDomain r a z) ∧ h.domain s = a ∧ (ofHistory h s).WellFormed h R ∧
      (ofHistory h s).IsLimit h C R (towerObject h G a) (towerRow h G a) := by
  obtain ⟨_,s,hs,ev⟩ := T.stages a ha
  have dom := h.initial_domain hs (fun i hi => (T.stages i (Model.ordinal_mem ha hi)).1.exists)
  have eqv (i : M) (hi : r i (h.domain s)) : object h s i = towerObject h G i ∧ h.second (h.value s i) = towerRow h G i := by
    have oi := Model.ordinal_mem ha (dom ▸ hi)
    have eq := h.initial_value hs (dom ▸ hi) (T.node_rel hX oi) (T.stages i oi).1
    simp [object,eq,node]
  have modl (i : M) (hi : r i (h.domain s)) := (eqv i hi).1 ▸ T.module hX (Model.ordinal_mem ha (dom ▸ hi))
  have arr (i : M) (hi : r i (h.domain s)) (j : M) (hj : r j (h.domain s)) (e : r i j) :
      Linear h (R 0) (object h s j) (object h s i) (leg h s i j) := by
    rw [(eqv i hi).1,(eqv j hj).1,leg,(eqv j hj).2]
    exact T.linear hX (Model.ordinal_mem ha (dom ▸ hj)) e
  have d := ofHistory_wellFormed h modl arr
  obtain ⟨Y,π,H,hL⟩ := c.limit_spec _ d
  have new : Rel r G a (node h Y π) := (ev _).2 (by simp [Choices.step,Choices.prior,dom,ne,lim,H])
  obtain ⟨ex,ef⟩ := T.node_value ha new
  exact ⟨s,hs,dom,d,ex ▸ ef ▸ hL⟩

end IsRecursion

/-- A limit cone of internal modules realizes each internal compatible family of elements. -/
theorem IsLimit.realizes {Y : Fields M} {π x : M} {D : Diagram M} (L : IsLimit h D C R Y π)
    (ring : RingAxioms h R) (d : D.WellFormed h R) (hx : r x (D.limitCarrier h)) :
    ∃ y, r y (Y 0) ∧ ∀ i, r i D.I → h.value (h.value π i) y = h.value x i := by
  obtain ⟨o⟩ := operations_nonempty d
  obtain ⟨F,hF,ev⟩ := o.projectionCone
  obtain ⟨g,hg,_⟩ := L.2.2 o.fields ((isModule_iff_rightModule h C R _).2 (o.rightModule d ring)) F hF
  exact ⟨h.value g x,h.value_mem hg.1.func hx,fun i hi => (hg.2 i hi x hx).trans (ev i hi x hx)⟩

end
end InternalModule.Diagram
end Cotorsion.GBC
