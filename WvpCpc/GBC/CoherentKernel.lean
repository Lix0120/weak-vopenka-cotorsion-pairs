import WvpCpc.GBC.CoherentRestriction

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) {I S : M}
local notation "k" => TwoElementRing.coefficients N

theorem hom_augmentation_kernel_terminal_zero (F : Presheaf h) (sub : SubsetOf r S (objects h I))
    {O : M} (mo : r O S) (maps : ∀ C, r C S → ∃ a, r a (graphInjections h O C))
    (one : ∃! z, r z (F.obj O)) {f : M}
    (lin : Linear h ((twoElementAlgebra N I S).fields 0) (augmentationKernel N I S F)
      (linearization N (terminal h) I S).fields f) :
    ∀ x, r x (augmentationKernel N I S F 0) → h.value f x=(linearization N (terminal h) I S).fields 1 := by
  let E := linearization N F I S
  let V := linearization N (terminal h) I S
  let J := augmentationKernel N I S F
  have modJ := kernel_module h (twoElementAlgebra_ring N I S) (rightModule N F I S)
    (rightModule N (terminal h) I S) ((augmentation F).moduleMap_linear N sub)
  have zeroJ := lin.map_zero h modJ (rightModule N (terminal h) I S)
  obtain ⟨z,mz,unique⟩ := one
  intro x mx
  obtain ⟨me,aug⟩ := (mem_kernelCarrier h).1 mx
  let v : Vector k (F.basis S) := ⟨x,me⟩
  let w : Vector k ((terminal h).basis S) := ⟨h.value f x,h.value_mem lin.func mx⟩
  have augv : Charts.augmentationMap F N sub v=0 := Subtype.ext aug
  change w.1 = (0 : Vector k ((terminal h).basis S)).1
  apply congrArg Subtype.val
  apply FreeModule.ext k
  intro i
  obtain ⟨C,mc,y,my,e⟩ := (terminal h).mem_basis.1 i.2
  obtain rfl : y=h.emptySet := or_self_iff.1 (h.mem_upair.1 my)
  rw [show i=terminalKey (h:=h) mc from Subtype.ext e.symm,coeff_zero]
  obtain ⟨a,ma⟩ := maps C mc
  let g := injectiveGenerator N _ (injectiveArrow_tag sub mo mc ma)
  have restriction : E.B.op g v=0 := by
    rw [restrict_to_singleton N F sub mo mc ma mz unique,augv,coeff_zero,zero_smul]
  have jzero : h.bin (J 3) g.1 x=J 1 :=
    (h.restrictBin_value (E.fields 3) g.2 mx).trans ((E.B.value g v).trans (congrArg Subtype.val restriction))
  have target : V.B.op g w=0 := by
    apply Subtype.ext
    exact (V.B.value g w).symm.trans ((lin.map_smul _ g.2 x mx).symm.trans
      ((congrArg (h.value f) jzero).trans zeroJ))
  have ev := terminal_restriction N sub mo mc ma w
  change coeff k (V.B.op g w) (terminalKey mo) = _ at ev
  rwa [target,coeff_zero,eq_comm] at ev

/-- The empty graph has a representative O in the skeleton with no vertices. -/
theorem exists_empty_object
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C) :
    ∃ O, r O S ∧ h.first O=h.emptySet := by
  let G := completeGraph h h.emptySet
  have emp : h.first G = h.emptySet := h.first_pair ..
  have sub : SubsetOf r (h.first G) I := fun x hx => (h.not_mem_empty x (emp ▸ hx)).elim
  obtain ⟨O,⟨mo,_,g,_,hg,_,_⟩,_⟩ := reps G (isGraph_completeGraph h _) ⟨_,h.IsFunction_of_values (h.identity_function _) (fun x hx => (h.identity_value hx).symm ▸ sub x hx),
    fun x hx y hy e => (h.identity_value hx).symm.trans (e.trans (h.identity_value hy))⟩
  refine ⟨O,mo,h.extensional _ _ (fun x => iff_of_false (fun hx => ?_) (h.not_mem_empty x))⟩
  exact h.not_mem_empty _ (emp ▸ h.value_mem (hg.values (h:=h)).1 hx)

theorem unique_empty_injection {O C : M} (go : IsGraph r O) (gc : IsGraph r C) (emp : h.first O=h.emptySet) :
    ∃! a, r a (graphInjections h O C) := by
  have none (x : M) : ¬ r x (h.first O) := emp.symm ▸ h.not_mem_empty x
  let f := h.identity (h.first O)
  have ff : IsFunction r (h.first O) (h.first C) f :=
    h.IsFunction_of_values (h.identity_function _) (fun x hx => (none x hx).elim)
  refine ⟨f,(mem_graphInjections h).2 ⟨IsGraphHom.of_values go gc ff (fun x _ _ hx _ => (none x hx).elim),
    ff,fun x hx => (none x hx).elim⟩,fun a ma => ?_⟩
  exact h.function_ext ((mem_graphInjections h).1 ma).2.func ff (fun x hx => (none x hx).elim)

/-- In Corollary A.1 every homomorphism J → k is zero. -/
theorem representable_hom_zero (sub : SubsetOf r S (objects h I))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C)
    {H : M} (gH : IsGraph r H) {f : M}
    (lin : Linear h ((twoElementAlgebra N I S).fields 0) (augmentationKernel N I S (injections H gH))
      (linearization N (terminal h) I S).fields f) :
    ∀ x, r x (augmentationKernel N I S (injections H gH) 0) → h.value f x=(linearization N (terminal h) I S).fields 1 := by
  obtain ⟨O,mo,emp⟩ := exists_empty_object reps
  have go := ((mem_objects h).1 (sub O mo)).2
  exact hom_augmentation_kernel_terminal_zero N (injections H gH) sub mo
    (fun C mc => (unique_empty_injection go ((mem_objects h).1 (sub C mc)).2 emp).exists)
    (unique_empty_injection go gH emp) lin

end
end Cotorsion.GBC.BoundedGraph.Presheaf
