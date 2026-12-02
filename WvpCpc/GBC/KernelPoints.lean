import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M}

/-- The projections of an internal module limit jointly distinguish its elements. -/
theorem IsLimit.ext_points {D : Diagram M} {Y : Fields M} {π x y : M} (L : IsLimit h D C R Y π)
    (ring : RingAxioms h R) (d : D.WellFormed h R) (hx : r x (Y 0)) (hy : r y (Y 0))
    (e : ∀ i, r i D.I → h.value (h.value π i) x = h.value (h.value π i) y) : x = y := by
  have hY := (isModule_iff_rightModule h C R Y).1 L.1
  obtain ⟨o⟩ := operations_nonempty d
  obtain ⟨P,hP,ep⟩ := o.projectionCone
  obtain ⟨a,ha,_⟩ := L.2.2 o.fields ((isModule_iff_rightModule h C R _).2 (o.rightModule d ring)) P hP
  obtain ⟨b,⟨hb,eb⟩,_⟩ := o.existsUnique_linearLift hY L.2.1
  have comp : h.compose b a = h.identity (Y 0) := (L.2.2 Y L.1 π L.2.1).unique
    ⟨hb.compose h hY ha.1,fun i hi z hz => by
      rw [h.compose_value hb.func hz,ha.2 i hi _ (h.value_mem hb.func hz),ep i hi _ (h.value_mem hb.func hz),eb z hz i hi]⟩
    ⟨Linear.identity h _ hY,fun _ _ _ hz => congrArg _ (h.identity_value hz)⟩
  have be : h.value b x = h.value b y := h.section_ext (h.value_mem hb.func hx) (h.value_mem hb.func hy)
    (fun i hi => (eb x hx i hi).trans ((e i hi).trans (eb y hy i hi).symm))
  have rt (z : M) (hz : r z (Y 0)) : h.value a (h.value b z) = z := by rw [← h.compose_value hb.func hz,comp,h.identity_value hz]
  exact (rt x hx).symm.trans ((congrArg _ be).trans (rt y hy))

namespace IsRecursion
variable {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M} (T : IsRecursion c hc X₀ G)
include T

theorem kernel_commutes (hX : RightModule h R X₀) {a b d x : M} (hd : OrdinalIn r d) (bd : r b d) (ab : r a b)
    (hx : r x (stageKernel h R G X₀ d 0)) :
    h.value (kernelMap h R G X₀ a b) (h.value (kernelMap h R G X₀ b d) x) = h.value (kernelMap h R G X₀ a d) x := by
  simp only [kernelMap,h.restrict_value _ hx,h.restrict_value _ (T.kernel_mapsTo hX hd bd hx)]
  exact T.commutes hX hd bd ab ((mem_kernelCarrier h).1 hx).1

/-- The kernels at limit ordinals realize each set-coded compatible family in exactly one way. -/
theorem kernel_points (ring : RingAxioms h R) (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a)
    (nz : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a) (s : M)
    (dom : ∀ p, r p s → InDomain r a p) (func : ∀ i, r i a → ∃! y, GraphEntry r s i y)
    (mem : ∀ i, r i a → r (h.value s i) (stageKernel h R G X₀ i 0))
    (co : ∀ i, r i a → ∀ j, r j i → h.value (kernelMap h R G X₀ j i) (h.value s i) = h.value s j) :
    ∃! y, r y (stageKernel h R G X₀ a 0) ∧ ∀ i, r i a → h.value (kernelMap h R G X₀ i a) y = h.value s i := by
  let Z := T.setTower ring hX
  obtain ⟨y,hy,ev⟩ := Z.limit a ha nz lim s dom func (fun i hi => ((mem_kernelCarrier h).1 (mem i hi)).1)
    (fun i hi j ji => by simpa [Z,setTower,kernelMap,h.restrict_value _ (mem _ hi)] using co i hi j ji)
  have ey (i : M) (hi : r i a) : h.value (towerMap h G i a) y = h.value s i := by simpa [Z,setTower] using ev i hi
  have z0 := h.empty_mem_ordinal ha nz
  have ky : r y (stageKernel h R G X₀ a 0) := (mem_kernelCarrier h).2 ⟨hy,by
    rw [rootArrow,if_neg nz,ey _ z0]
    exact (T.kernel_zero hX _).1 (mem _ z0)⟩
  refine ⟨y,⟨ky,fun i hi => (h.restrict_value _ ky).trans (ey i hi)⟩,fun z hz => ?_⟩
  obtain ⟨v,_,dv,d,L⟩ := T.continuous hX ha nz lim
  apply L.ext_points ring d ((mem_kernelCarrier h).1 hz.1).1 hy
  intro i hi
  have ia : r i a := dv ▸ (show r i (h.domain v) from hi)
  exact (h.restrict_value _ hz.1).symm.trans ((hz.2 _ ia).trans (ey i ia).symm)

end IsRecursion
end Cotorsion.GBC.InternalModule.Diagram
