import WvpCpc.GBC.PresheafModule

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The map δ_z ↦ δ_C for z in F(C), with image the entire constant module. -/
def HasSurjectiveAugmentation (N : NaturalNumbers h) (I S : M) (F : Presheaf h) :=
  ∃ g, Linear h ((twoElementAlgebra N I S).fields 0) (linearization N F I S).fields
    (linearization N (terminal h) I S).fields g ∧
    (∀ C, r C S → ∀ z, r z (F.obj C) →
      h.value g (FreeModule.basis (TwoElementRing.coefficients N) (F.basis S) (h.opair C z)) =
        FreeModule.basis (TwoElementRing.coefficients N) ((terminal h).basis S) (h.opair C h.emptySet)) ∧
    ∀ y, r y ((linearization N (terminal h) I S).fields 0) →
      ∃ x, r x ((linearization N F I S).fields 0) ∧ h.value g x = y

/-- A presheaf with nonempty values on the skeleton has surjective augmentation. -/
theorem augmentation_surjective (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (F : Presheaf h) (nonempty : ∀ C, r C S → ∃ z, r z (F.obj C)) :
    HasSurjectiveAugmentation N I S F := by
  let k := TwoElementRing.coefficients N
  let Y := terminal h
  let P := F.pointed I S
  let Q := Y.pointed I S
  let f := augmentation F
  obtain ⟨g,hg,val⟩ := f.linear N sub
  let c := (h.classMap_const g).apply h h.classMap_id
  let image := h.classImage c (coefficients k P.basis)
  have mem {y : M} : r y image ↔ ∃ x, r x (coefficients k P.basis) ∧ h.value g x = y :=
    h.mem_classImage c _ y
  have zero : r (FreeModule.zero k Q.basis) image := by
    have eq := val h.emptySet (F.mem_carrier.2 (Or.inl rfl))
    change h.value g (P.elem k h.emptySet) = Q.elem k (f.onGenerator h.emptySet) at eq
    rw [f.on_zero] at eq
    exact mem.2 ⟨_,FreeModule.zero_mem k P.basis,by simpa only [PointedRightAction.elem,P,Q,pointed,if_pos rfl] using eq⟩
  have A := FreeModule.module k Q.basis
  have closed : Closed (h := h) image k.fields (FreeModule.fields k Q.basis) := by
    refine ⟨?_,zero,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem.1 hy
      exact h.value_mem hg.func hx
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem.1 hx
      obtain ⟨v,hv,rfl⟩ := mem.1 hy
      exact mem.2 ⟨_,h.bin_mem (FreeModule.module k P.basis).add_func hu hv,hg.map_add u hu v hv⟩
    · intro a ha y hy
      obtain ⟨b,rfl⟩ := (TwoElementRing.mem_carrier h).1 ha
      have cy : r y ((FreeModule.fields k Q.basis) 0) := by
        obtain ⟨x,hx,rfl⟩ := mem.1 hy
        exact h.value_mem hg.func hx
      cases b
      · exact (A.zero_smul y cy).symm ▸ zero
      · exact (A.one_smul y cy).symm ▸ hy
  have basis (C : M) (c : r C S) (z : M) (hz : r z (F.obj C)) :
      h.value g (FreeModule.basis k P.basis (h.opair C z)) = FreeModule.basis k Q.basis (h.opair C h.emptySet) := by
    let i : Point (r := r) P.basis := ⟨h.opair C z,F.mem_basis.2 ⟨C,c,z,hz,rfl⟩⟩
    let j : Point (r := r) Q.basis := ⟨h.opair C h.emptySet,Y.mem_basis.2 ⟨C,c,_,h.mem_upair.2 (Or.inl rfl),rfl⟩⟩
    have e : f.onGenerator i.1 = j.1 := f.on_pair C z
    have m := ((P.nonzero _).1 i.2).1
    have d := val i.1 m
    exact (congrArg (h.value g) (congrArg Subtype.val (P.vector_basis k i m)).symm).trans
      (d.trans ((congrArg (Q.elem k) e).trans (congrArg Subtype.val (Q.vector_basis k j ((Q.nonzero _).1 j.2).1))))
  refine ⟨g,hg,basis,fun y hy => mem.1 (mem_of_basis k closed ⟨y,hy⟩ (fun i _ => ?_))⟩
  obtain ⟨C,hC,z,hz,ei⟩ := Y.mem_basis.1 i.2
  have ez : z = h.emptySet := (h.mem_upair.1 hz).elim (fun e => e) (fun e => e)
  subst z
  obtain ⟨w,hw⟩ := nonempty C hC
  let x := h.opair C w
  have mx := F.mem_carrier.2 (Or.inr (F.mem_basis.2 ⟨C,hC,w,hw,rfl⟩))
  have e : f.onGenerator x = i.1 := (f.on_pair C w).trans ei
  have m : r (f.onGenerator x) Q.carrier := f.generator_mem sub mx
  have vEq : (Q.vector k (f.onGenerator x) m).1 = (basisVector k i).1 := by
    exact (congrArg (Q.elem k) e).trans (congrArg Subtype.val (Q.vector_basis k i ((Q.nonzero _).1 i.2).1))
  exact mem.2 ⟨_,(P.vector k x mx).2,(val x mx).trans vEq⟩

/-- The maps εₐ and u₀ of §2 are onto. -/
theorem augmentations (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (T : ReverseGraphSystem h) {i : M} (oi : OrdinalIn r i) :
    HasSurjectiveAugmentation N I S (stage T I oi) ∧
      HasSurjectiveAugmentation N I S (injections _ (isGraph_completeGraph h I)) := by
  refine ⟨augmentation_surjective N sub _ (fun C hC => stage_nonempty T I oi (sub C hC)),?_⟩
  apply augmentation_surjective N sub
  intro C hC
  exact ⟨_,graphInjection_completeGraph h ((mem_objects h).1 (sub C hC)).2 (vertices h (sub C hC))⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
