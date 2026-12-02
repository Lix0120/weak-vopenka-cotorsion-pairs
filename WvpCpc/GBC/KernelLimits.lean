import WvpCpc.GBC.KernelTower

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {b f : M}

theorem Linear.of_codRestrict (B : Closed (h:=h) b R Y) (lin : Linear h (R 0) X (submodule h R Y b) f) :
    Linear h (R 0) X Y f := by
  have mem (x : M) (hx : r x (X 0)) : r (h.value f x) b := h.value_mem lin.func hx
  exact ⟨Model.IsFunction_mono lin.func B.subset,fun x hx y hy => (lin.map_add _ hx _ hy).trans (h.restrictBin_value _ (mem x hx) (mem y hy)),
    fun a ha x hx => (lin.map_smul _ ha _ hx).trans (h.restrictBin_value _ ha (mem x hx))⟩

namespace Diagram.IsRecursion
variable {C : Fin 2 → Set M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
include T

/-- The kernels of the projections onto the initial module form a continuous inverse tower. -/
theorem kernel_continuous (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) (ne : a ≠ h.emptySet)
    (lim : h.successor (h.unionSet a) ≠ a) {Z : Fields M} (hZ : IsModule h C R Z) {F : M}
    (hF : ∀ i, r i a → Linear h (R 0) Z (stageKernel h R G X₀ i) (h.value F i))
    (co : ∀ i, r i a → ∀ j, r j i → ∀ x, r x (Z 0) →
      h.value (kernelMap h R G X₀ j i) (h.value (h.value F i) x) = h.value (h.value F j) x) :
    ∃! g, Linear h (R 0) Z (stageKernel h R G X₀ a) g ∧ ∀ i, r i a → ∀ x, r x (Z 0) →
      h.value (kernelMap h R G X₀ i a) (h.value g x) = h.value (h.value F i) x := by
  obtain ⟨s,re,dom,_,L⟩ := T.continuous hX ha ne lim
  let D := ofHistory h s
  have stage (i : M) (hi : r i a) : D.stage h i = towerObject h G i := by
    have oi := Model.ordinal_mem ha hi
    have E := h.initial_value re hi (T.node_rel hX oi) (T.stages i oi).1
    rw [show D.stage h i = object h s i from ofHistory_stage h (dom ▸ hi)]
    simp [object,E,node]
  have trans (i j : M) (hj : r j a) (ij : r i j) : D.transition h i j = towerMap h G i j := by
    have oj := Model.ordinal_mem ha hj
    have E := h.initial_value re hj (T.node_rel hX oj) (T.stages j oj).1
    rw [show D.transition h i j = leg h s i j from ofHistory_transition h (dom ▸ ha.1 _ hj _ ij) (dom ▸ hj) ij]
    simp [leg,E,node,towerMap]
  have di : D.I = a := dom
  have da (i : M) (oi : OrdinalIn r i) := kernel_closed h (T.module hX oi) hX (T.root_linear hX oi)
  have cone : D.IsCone h R Z F := by
    refine ⟨fun i hi => ?_,fun j _ i hi edge x hx => ?_⟩
    · rw [stage i (di ▸ hi)]
      exact (hF i (di ▸ hi)).of_codRestrict (da i (Model.ordinal_mem ha (di ▸ hi)))
    · have ji := (h.pair_mem_membershipPairs.1 edge).2.2
      have hi' : r i a := di ▸ hi
      rw [trans j i hi' ji]
      have ee := co i hi' j ji x hx
      rwa [kernelMap,h.restrict_value _ (h.value_mem (hF i hi').func hx)] at ee
  obtain ⟨g,hg,uniq⟩ := L.2.2 Z hZ F cone
  have z0 := h.empty_mem_ordinal ha ne
  have into (x : M) (hx : r x (Z 0)) : r (h.value g x) (stageKernel h R G X₀ a 0) := by
    refine (mem_kernelCarrier h).2 ⟨h.value_mem hg.1.func hx,?_⟩
    rw [rootArrow,if_neg ne]
    have e := hg.2 h.emptySet (show r h.emptySet D.I from di ▸ z0) x hx
    exact e.trans ((T.kernel_zero hX _).1 (h.value_mem (hF _ z0).func hx))
  refine ⟨g,⟨hg.1.codRestrict into,fun i hi x hx => ?_⟩,fun k hk => ?_⟩
  · exact (h.restrict_value _ (into x hx)).trans (hg.2 i (show r i D.I from di ▸ hi) x hx)
  · refine uniq k ⟨hk.1.of_codRestrict (da a ha),fun i hi x hx => ?_⟩
    have e := hk.2 i (di ▸ hi) x hx
    rwa [kernelMap,h.restrict_value _ (h.value_mem hk.1.func hx)] at e

end Diagram.IsRecursion
end Cotorsion.GBC.InternalModule
