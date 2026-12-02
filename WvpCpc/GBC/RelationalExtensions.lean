import WvpCpc.GBC.RelationalModuleMaps
import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.RelationalLanguage.Presheaf
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N}
noncomputable section

abbrev augmentationKernel (F : L.Presheaf) (C : L.Category) : Fields M :=
  kernel h C.algebra.fields (F.linearization C).fields ((terminal L).linearization C).fields ((augmentation F).moduleMap C)

theorem augmentation_onto (F : L.Presheaf) (C : L.Category) (ne : ∀ X, r X C.objects → ∃ z, r z (F.obj X))
    {y : M} (my : r y (((terminal L).linearization C).fields 0)) :
    ∃ x, r x ((F.linearization C).fields 0) ∧ h.value ((augmentation F).moduleMap C) x=y := by
  apply (augmentation F).moduleMap_onto C _ my
  intro X mX v mv
  obtain ⟨z,mz⟩ := ne X mX
  exact ⟨z,mz,(h.mem_upair.1 mv).elim Eq.symm Eq.symm⟩

/-- The short exact sequence 0 → Kα → Eα → k̲ → 0 in Theorem 3.1. -/
theorem kernel_sequence (T : L.GenericReverseSystem) (κ : M) {a : M} (oa : OrdinalIn r a) :
    let C := T.category L κ
    let F := stage T a
    let K := F.augmentationKernel C
    RightModule h C.algebra.fields K ∧ ExactSequence h (C.algebra.fields 0) K
      (F.linearization C).fields ((terminal L).linearization C).fields (h.identity (K 0)) ((augmentation F).moduleMap C) := by
  intro C F K
  have E := F.rightModule C
  have V := (terminal L).rightModule C
  have lin := (augmentation F).moduleMap_linear C
  exact ⟨kernel_module h C.algebra_ring E V lin,kernel_exact h E V lin (fun _ my =>
    augmentation_onto F C (fun _ mX => T.presheaf_nonempty oa mX) my)⟩

theorem inclusion_injective (C : L.Category) (T : L.GenericReverseSystem) (a : M) :
    Injection h (((injections L (T.obj a)).linearization C).fields 0) (((stage T a).linearization C).fields 0) ((inclusion T a).moduleMap C) := by
  let F := injections L (T.obj a)
  let i := inclusion T a
  apply map_injection
  refine ⟨i.basisMap_function C,?_⟩
  intro x mx y my eq
  obtain ⟨_,_,_,_,rfl⟩ := F.mem_basis.1 mx
  obtain ⟨_,_,_,_,rfl⟩ := F.mem_basis.1 my
  rw [i.basisMap_value C mx,i.basisMap_value C my,i.on_pair,i.on_pair] at eq
  obtain ⟨e,d⟩ := h.opair_inj eq
  exact congrArg₂ h.opair e (h.opair_inj d).2

theorem augmentation_inclusion (C : L.Category) (T : L.GenericReverseSystem) (a : M) :
    h.compose ((inclusion T a).moduleMap C) ((augmentation (stage T a)).moduleMap C) =
      (augmentation (injections L (T.obj a))).moduleMap C := by
  let F := injections L (T.obj a)
  let G := stage T a
  let i := inclusion T a
  let e := augmentation G
  let u := augmentation F
  let k := TwoElementRing.coefficients N
  rw [Hom.moduleMap,Hom.moduleMap,FreeModule.map_comp k (i.basisMap_function C) (e.basisMap_function C)]
  apply congrArg (FreeModule.map k (F.basis C.objects) ((terminal L).basis C.objects))
  apply h.function_ext (h.compose_function (i.basisMap_function C) (e.basisMap_function C)) (u.basisMap_function C)
  intro x mx
  rw [h.compose_value (i.basisMap_function C) mx,e.basisMap_value C (h.value_mem (i.basisMap_function C) mx),i.basisMap_value C mx,u.basisMap_value C mx]
  obtain ⟨X,_,z,_,rfl⟩ := F.mem_basis.1 mx
  rw [i.on_pair,e.on_pair,u.on_pair]
  rfl

end
end Cotorsion.GBC.RelationalLanguage.Presheaf
