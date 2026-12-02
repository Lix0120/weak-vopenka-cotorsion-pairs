import WvpCpc.GBC.FirstStage

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {a b f : M}

theorem Linear.codRestrict (lin : Linear h (R 0) X Y f)
    (maps : ∀ x, r x (X 0) → r (h.value f x) b) : Linear h (R 0) X (submodule h R Y b) f := by
  refine ⟨h.IsFunction_of_values lin.func maps,fun x hx y hy => ?_,fun s hs x hx => ?_⟩
  · exact (lin.map_add x hx y hy).trans (h.restrictBin_value (Y 2) (maps x hx) (maps y hy)).symm
  · exact (lin.map_smul s hs x hx).trans (h.restrictBin_value (Y 3) hs (maps x hx)).symm

theorem Linear.restriction (lin : Linear h (R 0) X Y f) (A : Closed (h:=h) a R X)
    (maps : ∀ x, r x a → r (h.value f x) b) : Linear h (R 0) (submodule h R X a) (submodule h R Y b) (h.restrict f a) := by
  refine ⟨h.restrict_function maps,fun x hx y hy => ?_,fun s hs x hx => ?_⟩
  · change r x a at hx
    change r y a at hy
    change h.value (h.restrict f a) (h.bin (h.restrictBin (X 2) a a) x y) = h.bin (h.restrictBin (Y 2) b b) _ _
    rw [h.restrictBin_value _ hx hy,h.restrict_value _ (A.add_mem _ hx _ hy),h.restrict_value _ hx,h.restrict_value _ hy,
      h.restrictBin_value _ (maps _ hx) (maps _ hy),lin.map_add _ (A.subset _ hx) _ (A.subset _ hy)]
  · change r x a at hx
    change h.value (h.restrict f a) (h.bin (h.restrictBin (X 3) (R 0) a) s x) = h.bin (h.restrictBin (Y 3) (R 0) b) _ _
    rw [h.restrictBin_value _ hs hx,h.restrict_value _ (A.smul_mem _ hs _ hx),h.restrict_value _ hx,
      h.restrictBin_value _ hs (maps _ hx),lin.map_smul _ hs _ (A.subset _ hx)]

namespace Diagram
variable {C : Fin 2 → Set M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
noncomputable section

def kernelMap (h : Model r classes) (R : RingFields M) (G : Set M) (X₀ : Fields M) (i j : M) :=
  h.restrict (towerMap h G i j) (stageKernel h R G X₀ j 0)

namespace IsRecursion
variable (T : IsRecursion c hc X₀ G)
include T

theorem root_comp (hX : RightModule h R X₀) {i j x : M} (oj : OrdinalIn r j) (ij : r i j) (hx : r x (towerObject h G j 0)) :
    h.value (rootArrow h G X₀ i) (h.value (towerMap h G i j) x) = h.value (rootArrow h G X₀ j) x := by
  have nj : j ≠ h.emptySet := fun e => h.not_mem_empty i (e ▸ ij)
  by_cases e : i = h.emptySet
  · subst i
    rw [rootArrow,if_pos rfl,rootArrow,if_neg nj]
    exact h.identity_value (T.base ▸ h.value_mem (T.linear hX oj ij).func hx)
  · have oi := Model.ordinal_mem oj ij
    simpa only [rootArrow,if_neg e,if_neg nj] using T.commutes hX oj ij (h.empty_mem_ordinal oi e) hx

theorem kernel_zero (hX : RightModule h R X₀) (x : M) :
    r x (stageKernel h R G X₀ h.emptySet 0) ↔ x = X₀ 1 := by
  change r x (kernelCarrier h (towerObject h G h.emptySet 0) (X₀ 1) (rootArrow h G X₀ h.emptySet)) ↔ _
  rw [mem_kernelCarrier h,T.base,rootArrow,if_pos rfl]
  exact ⟨fun ⟨hx,eq⟩ => (h.identity_value hx).symm.trans eq,fun e => by subst x; exact ⟨hX.zero_mem,h.identity_value hX.zero_mem⟩⟩

theorem kernel_mapsTo (hX : RightModule h R X₀) {i j x : M} (oj : OrdinalIn r j) (ij : r i j) (hx : r x (stageKernel h R G X₀ j 0)) :
    r (h.value (towerMap h G i j) x) (stageKernel h R G X₀ i 0) := by
  obtain ⟨hx,eq⟩ := (mem_kernelCarrier h).1 hx
  exact (mem_kernelCarrier h).2 ⟨h.value_mem (T.linear hX oj ij).func hx,(T.root_comp hX oj ij hx).trans eq⟩

theorem kernel_linear (hX : RightModule h R X₀) {i j : M} (oj : OrdinalIn r j) (ij : r i j) :
    Linear h (R 0) (stageKernel h R G X₀ j) (stageKernel h R G X₀ i) (kernelMap h R G X₀ i j) :=
  (T.linear hX oj ij).restriction (kernel_closed h (T.module hX oj) hX (T.root_linear hX oj))
    (fun _ hx => T.kernel_mapsTo hX oj ij hx)

theorem kernel_surjective (ring : RingAxioms h R) (hX : RightModule h R X₀) {i j : M} (oj : OrdinalIn r j) (ij : r i j)
    {x : M} (hx : r x (stageKernel h R G X₀ i 0)) : ∃ y, r y (stageKernel h R G X₀ j 0) ∧ h.value (kernelMap h R G X₀ i j) y = x := by
  obtain ⟨hx,ex⟩ := (mem_kernelCarrier h).1 hx
  obtain ⟨y,hy,ey⟩ := T.bonding_surjective ring hX oj ij hx
  have E := T.root_comp hX oj ij hy
  rw [ey,ex] at E
  have ky : r y (stageKernel h R G X₀ j 0) := (mem_kernelCarrier h).2 ⟨hy,E.symm⟩
  exact ⟨y,ky,(h.restrict_value _ ky).trans ey⟩

/-- Restriction to the kernels of the projections onto the initial module gives the short exact successor sequences. -/
theorem kernel_successor_sequence (ring : RingAxioms h R) (hX : RightModule h R X₀) {i : M} (oi : OrdinalIn r i)
    (out : InternalModule.code h (towerObject h G i) ∉ C 0) :
    ∃ B : Fields M, ∃ j, IsModule h C R B ∧ InternalModule.code h B ∈ C 1 ∧
      ShortExact h C R B (stageKernel h R G X₀ (h.successor i)) (stageKernel h R G X₀ i) j (kernelMap h R G X₀ i (h.successor i)) := by
  obtain ⟨B,j,hB,bB,hs,_⟩ := T.successor_exact hX oi out
  have seq := (shortExact_iff h C).1 hs
  let d := h.successor i
  have od := h.successor_ordinal oi
  have e : r i d := (h.mem_successor _ _).2 (Or.inl rfl)
  have sub (x : M) (hx : r x (B 0)) : r (h.value j x) (stageKernel h R G X₀ d 0) := by
    have yy := h.value_mem seq.left.func hx
    have zero := (seq.exact _ yy).2 ⟨x,hx,rfl⟩
    have eq := T.root_comp hX od e yy
    change h.value (towerMap h G i d) (h.value j x) = _ at zero
    rw [zero,(T.root_linear hX oi).map_zero h (T.module hX oi) hX] at eq
    exact (mem_kernelCarrier h).2 ⟨yy,eq.symm⟩
  apply Exists.intro B
  refine ⟨j,hB,bB,(shortExact_iff h C).2 ⟨seq.left.codRestrict sub,T.kernel_linear hX od e,seq.injective,
    fun x hx => T.kernel_surjective ring hX od e hx,fun x hx => ?_⟩⟩
  change h.value (h.restrict (towerMap h G i d) (stageKernel h R G X₀ d 0)) x = towerObject h G i 1 ↔ _
  rw [h.restrict_value _ hx]
  exact seq.exact x ((mem_kernelCarrier h).1 hx).1

end IsRecursion
end
end Diagram
end Cotorsion.GBC.InternalModule
