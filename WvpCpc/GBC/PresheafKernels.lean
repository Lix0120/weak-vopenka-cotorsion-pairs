import WvpCpc.GBC.PresheafFamilies
import WvpCpc.GBC.PresheafMaps
import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem augmentation_onto (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (F : Presheaf h) (ne : ∀ C, r C S → ∃ z, r z (F.obj C)) :
    ∀ y, r y ((linearization N (terminal h) I S).fields 0) →
      ∃ x, r x ((linearization N F I S).fields 0) ∧
        h.value ((augmentation F).moduleMap N S) x = y := by
  obtain ⟨g,lg,ev,onto⟩ := augmentation_surjective N sub F ne
  let k := TwoElementRing.coefficients N
  let f := augmentation F
  have eq := (linearization N F I S).hom_ext k (linearization N (terminal h) I S)
    (twoElementAlgebra N I S) (f.moduleMap_linear N sub) lg (fun i => by
      obtain ⟨C,hC,z,hz,d⟩ := F.mem_basis.1 i.2
      have q : f.onGenerator i.1 = h.opair C h.emptySet := d ▸ f.on_pair C z
      exact (f.map_generator N sub i.2).trans ((congrArg (FreeModule.basis k ((terminal h).basis S)) q).trans ((ev C hC z hz).symm.trans (congrArg (fun x => h.value g (FreeModule.basis k (F.basis S) x)) d))))
  exact eq.symm ▸ onto

abbrev augmentationKernel (N : NaturalNumbers h) (I S : M) (F : Presheaf h) : Fields M :=
  kernel h (twoElementAlgebra N I S).fields (linearization N F I S).fields (linearization N (terminal h) I S).fields
    ((augmentation F).moduleMap N S)

/-- The short exact sequences 0 → Kₐ → Eₐ → k̲ → 0 in §2. -/
theorem kernel_sequence (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (T : ReverseGraphSystem h) {i : M} (oi : OrdinalIn r i) :
    let F := stage T I oi
    let K := augmentationKernel N I S F
    RightModule h (twoElementAlgebra N I S).fields K ∧
      ExactSequence h ((twoElementAlgebra N I S).fields 0) K (linearization N F I S).fields
        (linearization N (terminal h) I S).fields (h.identity (K 0)) ((augmentation F).moduleMap N S) := by
  intro F K
  have E := rightModule N F I S
  have V := rightModule N (terminal h) I S
  have l := (augmentation F).moduleMap_linear N sub
  exact ⟨kernel_module h (twoElementAlgebra_ring N I S) E V l,kernel_exact h E V l
    (augmentation_onto N sub F (fun C hc => stage_nonempty T I oi (sub C hc)))⟩

/-- The codes of the kernels Kₐ extend to a class map on all sets in the model. -/
theorem kernel_family (N : NaturalNumbers h) (I S : M) (T : ReverseGraphSystem h) :
    ∃ K : M → Fields M, h.ClassMap (fun p => code h (K p)) ∧
      ∀ i (oi : OrdinalIn r i), K i = augmentationKernel N I S (stage T I oi) := by
  let N₀ := (linearization N (terminal h) I S).fields
  let R := (twoElementAlgebra N I S).fields
  let O (p : M) := T.presheaf I (h.first p) (h.second p)
  have cO : h.ClassMap O := T.presheaf_class I h.classMap_first h.classMap_second
  let B := familyBasis cO S
  have b (i : M) (oi : OrdinalIn r i) : (stage T I oi).basis S = B i :=
    familyBasis_eq cO S i (stage T I oi) (fun C => by simp [O,stage])
  let Y := terminal h
  let f := augmentation Y
  let c := h.classMap_second.comp h f.generator_class
  let t (p : M) := h.table _ c h.emptySet (B p)
  have ct : h.ClassMap t := Model.ClassMap.table_params h c (h.classMap_const _) (familyBasis_class cO S)
  let k := TwoElementRing.coefficients N
  let e (p : M) := FreeModule.map k (B p) (Y.basis S) (t p)
  have ce : h.ClassMap e := FreeModule.map_class k (familyBasis_class cO S) (h.classMap_const _) ct
  obtain ⟨E,cE,ev⟩ := stage_family N I S T
  let K (p : M) := kernel h R (E p) N₀ (e p)
  have cV := classMap_kernelCarrier (cE 0) (h.classMap_const (N₀ 1)) ce
  have ck (j : Fin 4) : h.ClassMap (fun p => K p j) := by
    fin_cases j
    · exact cV
    · exact cE 1
    · exact h.classMap_restrictBin (cE 2) cV cV
    · exact h.classMap_restrictBin (cE 3) (h.classMap_const (R 0)) cV
  refine ⟨K,((ck 0).pair h (ck 1)).pair h ((ck 2).pair h (ck 3)),?_⟩
  intro i oi
  obtain ⟨E',eq,_⟩ := ev i oi
  have eE := ((linearization N (stage T I oi) I S).fields_unique E').trans eq
  have epsilon : (augmentation (stage T I oi)).moduleMap N S = e i := by
    change FreeModule.map k ((stage T I oi).basis S) (Y.basis S)
      (h.table _ c h.emptySet ((stage T I oi).basis S)) = _
    rw [b i oi]
  exact congrArg₂ (fun X p => kernel h R X N₀ p) eE.symm epsilon.symm

end
end Cotorsion.GBC.BoundedGraph.Presheaf
