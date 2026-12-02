import WvpCpc.GBC.SetTower

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
theorem function_of_entries {a b s : M} (dom : ∀ p, r p s → InDomain r a p)
    (func : ∀ i, r i a → ∃! y, GraphEntry r s i y) (mem : ∀ i, r i a → r (h.value s i) b) : IsFunction r a b s := by
  refine ⟨fun p hp => ?_,func⟩
  obtain ⟨i,hi,y,e⟩ := dom p hp
  have yval := h.value_of_single_entry (show GraphEntry r s i y from ⟨p,hp,e⟩)
    (fun z hz => (func i hi).unique hz ⟨p,hp,e⟩)
  exact ⟨i,y,hi,yval ▸ mem i hi,e⟩
end Model

namespace InternalModule.Diagram.IsRecursion
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
include T

theorem successor_identity (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) (inside : InternalModule.code h (towerObject h G a) ∈ C 0) :
    towerObject h G (h.successor a) = towerObject h G a ∧ towerMap h G a (h.successor a) = h.identity (towerObject h G a 0) := by
  let b := h.successor a
  have hb := h.successor_ordinal ha
  obtain ⟨_,s,hs,ev⟩ := T.stages b hb
  have dom := h.initial_domain hs (fun i hi => (T.stages i (Model.ordinal_mem hb hi)).1.exists)
  have pr : Choices.prior h s = a := by rw [Choices.prior,dom,h.union_successor ha]
  have ab : r a b := (h.mem_successor _ _).2 (Or.inl rfl)
  have old := h.initial_value hs ab (T.node_rel hX ha) (T.stages a ha).1
  have spec : Choices.previousObject h s = InternalModule.code h (towerObject h G a) := by simp [Choices.previousObject,Choices.previousNode,pr,old,node]
  obtain ⟨eo,ef⟩ := c.next_of_inside spec inside
  have eqv : c.successorNode hc s = node h (towerObject h G a) (h.second (c.successorNode hc s)) := by simp [Choices.successorNode,node,eo]
  have nz : h.domain s ≠ h.emptySet := fun e => h.successor_ne_empty a (dom.symm.trans e)
  have es : h.successor (Choices.prior h s) = h.domain s := (congrArg h.successor pr).trans dom.symm
  have new : Rel r G b (node h (towerObject h G a) (h.second (c.successorNode hc s))) := (ev _).2 (by rw [Choices.step,if_neg nz,if_pos es]; exact eqv.symm)
  obtain ⟨ex,er⟩ := T.node_value hb new
  exact ⟨ex,by rw [towerMap,er,(c.successor_value hc s).2 a (dom ▸ ab),pr,if_pos rfl,ef]⟩

theorem successor_onto (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) {x : M} (hx : r x (towerObject h G a 0)) :
    ∃ y, r y (towerObject h G (h.successor a) 0) ∧ h.value (towerMap h G a (h.successor a)) y = x := by
  by_cases inside : InternalModule.code h (towerObject h G a) ∈ C 0
  · obtain ⟨eo,ef⟩ := T.successor_identity hX ha inside
    exact ⟨x,eo ▸ hx,ef ▸ h.identity_value hx⟩
  · obtain ⟨K,j,_,_,sh,_⟩ := T.successor_exact hX ha inside
    exact ((shortExact_iff h C).1 sh).surjective x hx

/-- The tower of underlying sets and its internal realization of compatible elements at limits. -/
noncomputable def setTower (ring : RingAxioms h R) (hX : RightModule h R X₀) : ClassSetTower h where
  carrier := fun a => towerObject h G a 0
  transition := fun p => towerMap h G (h.first p) (h.second p)
  carrier_class := ((T.nodeMap_class.comp h h.classMap_first).comp h h.classMap_first).comp h h.classMap_first
  transition_class := T.bonding_class
  func := fun i j hj ij => by simpa using (T.linear hX hj ij).func
  comp := fun i j k hk jk ij x hx => by simpa using T.commutes hX hk jk ij hx
  surj_succ := fun a ha x hx => by simpa using T.successor_onto hX ha hx
  limit := by
    intro a ha nz lim s dom hs mem comp
    obtain ⟨v,re,dev,d,L⟩ := T.continuous hX ha nz lim
    let D := ofHistory h v
    have obj (i : M) (hi : r i a) : D.stage h i = towerObject h G i := by
      have oi := Model.ordinal_mem ha hi
      have eq := h.initial_value re hi (T.node_rel hX oi) (T.stages i oi).1
      rw [show D.stage h i = object h v i from ofHistory_stage h (dev ▸ hi)]
      simp [object,eq,node]
    have arrow (i j : M) (hj : r j a) (ij : r i j) : D.transition h i j = towerMap h G i j := by
      have oj := Model.ordinal_mem ha hj
      have eq := h.initial_value re hj (T.node_rel hX oj) (T.stages j oj).1
      rw [show D.transition h i j = leg h v i j from ofHistory_transition h (dev ▸ ha.1 _ hj _ ij) (dev ▸ hj) ij]
      simp [leg,eq,node,towerMap]
    have valid (i : M) (hi : r i a) : r (h.value s i) (h.value D.U i) := by
      change r (h.value s i) (D.stage h i 0)
      rw [obj i hi]
      exact mem i hi
    have compatible : r s (D.limitCarrier h) := by
      apply h.mem_sections.2
      have domD : D.I = a := dev
      refine ⟨h.function_of_entries (domD ▸ dom) (domD ▸ hs) (fun i hi => h.mem_familyUnion (valid i (domD ▸ hi))),
        fun i hi => valid i (domD ▸ hi),fun i hi j hj e => ?_⟩
      have ij := (h.pair_mem_membershipPairs.1 e).2.2
      change h.value (D.transition h i j) (h.value s j) = h.value s i
      rw [arrow i j (domD ▸ hj) ij]
      simpa using comp j (domD ▸ hj) i ij
    obtain ⟨y,hy,ey⟩ := L.realizes ring d compatible
    exact ⟨y,hy,fun i hi => by simpa [towerMap] using ey i (show r i (h.domain v) from dev ▸ hi)⟩

/-- Each bonding map in the ordinal tower of Corollary 1.2 is onto. -/
theorem bonding_surjective (ring : RingAxioms h R) (hX : RightModule h R X₀) {a b : M} (hb : OrdinalIn r b) (ab : r a b)
    {x : M} (hx : r x (towerObject h G a 0)) :
    ∃ y, r y (towerObject h G b 0) ∧ h.value (towerMap h G a b) y = x := by
  have H := (T.setTower ring hX).surjective hb ab hx
  simpa [ClassSetTower.map,setTower] using H

end InternalModule.Diagram.IsRecursion
end Cotorsion.GBC
