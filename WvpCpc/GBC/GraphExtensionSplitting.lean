import WvpCpc.GBC.AffineSection
import WvpCpc.GBC.FiberTranslationSections
import WvpCpc.GBC.GraphExtensions

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h) {I S : M} (oi : OrdinalIn r I)
variable (inf : SubsetOf r N.set I) (initial : ∀ b, r b I → ∀ f, ¬ Injection h I b f)
variable (sub : SubsetOf r S (objects h I))
variable (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C)
variable (T : ReverseGraphSystem h)
variable (larger : ∀ i, OrdinalIn r i → ∀ f, ¬ Injection h (h.first (T.obj i)) I f)
variable (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
noncomputable section

include oi inf initial sub reps larger inc in
/-- Equation (1) and the affine system in §2 give the unique splitting of every extension of Mᵦ by Kₐ. -/
theorem unique_section_of_coloring {α β : M} (oα : OrdinalIn r α) (oβ : OrdinalIn r β)
    (bd : BoundedSubadditive N (smallSubsets h (T.obj β) I))
    {E : Fields M} {j q : M} (mE : RightModule h (twoElementAlgebra N I S).fields E)
    (seq : ExactSequence h ((twoElementAlgebra N I S).fields 0) (augmentationKernel N I S (stage T I oα)) E
      (linearization N (injections _ (T.graph β oβ)) I S).fields j q) :
    ∃! f, Linear h ((twoElementAlgebra N I S).fields 0) (linearization N (injections _ (T.graph β oβ)) I S).fields E f ∧
      ∀ x, r x ((linearization N (injections _ (T.graph β oβ)) I S).fields 0) → h.value q (h.value f x)=x := by
  let H := T.obj β
  let F := stage T I oα
  let J := smallSubsets h H I
  have gH := T.graph β oβ
  obtain ⟨D⟩ := charts (h:=h) reps H
  obtain ⟨z,mz,_⟩ := T.unique_presheaf larger inc oα oβ
  have m : r z (F.obj H) := mz
  have van := fun f => hom_injections_kernel_zero N oi inf initial sub reps T larger inc (f:=f) oα oβ
  have zero : D.LinearSectionsZero F (TwoElementRing.coefficients N) z := D.coordinate_sections_zero F N sub gH m van
  obtain ⟨o,co,mo⟩ := D.exists_origins F N sub gH mE seq
  let tr := D.fiberTranslations F N sub gH mE seq co mo m
  obtain ⟨p,ip⟩ := N.product_injection_of_initial oi inf initial
  have dir : Directed (r:=r) J := fun u hu v hv => ⟨_,unionPair_small N ip hu hv,
    fun _ hx => h.mem_unionPair.2 (Or.inl hx),fun _ hx => h.mem_unionPair.2 (Or.inr hx)⟩
  have ne : ∃ u, r u J := ⟨h.emptySet,(mem_smallSubsets h).2 ⟨fun _ hx => (h.not_mem_empty _ hx).elim,h.identity h.emptySet,
    h.IsFunction_of_values (h.identity_function h.emptySet) (fun _ hx => (h.not_mem_empty _ hx).elim),fun _ hx => (h.not_mem_empty _ hx).elim⟩⟩
  obtain ⟨f,_,mem,res⟩ := tr.affine_section sub gH m ne dir bd zero (Charts.Translations.two_coefficients N)
  obtain ⟨w,hw,_⟩ := D.fiberFamily_of_coordinates F N sub gH mE seq co mo m mem res
  exact (D.unique_section_iff_fiberFamily sub gH N mE seq (kernel_sequence N sub T oα).1 van).2 ⟨w,hw⟩

include oi inf initial sub reps larger inc in
theorem orthogonal_of_coloring {α β : M} (oα : OrdinalIn r α) (oβ : OrdinalIn r β)
    (bd : BoundedSubadditive N (smallSubsets h (T.obj β) I)) :
    Orthogonal h (fun _ => ∅) (twoElementAlgebra N I S).fields
      (linearization N (injections _ (T.graph β oβ)) I S).fields (augmentationKernel N I S (stage T I oα)) := by
  intro E e j q seq
  apply (hasSection_iff h _).2
  exact (unique_section_of_coloring N oi inf initial sub reps T larger inc oα oβ bd
    ((isModule_iff_rightModule h _ _ E).1 e) ((shortExact_iff h _).1 seq)).exists

include oi inf initial sub reps larger inc in
/-- The cotorsion pair in §2 for which the cyclic module k has no precover. -/
theorem no_precover_of_colorings
    (bd : ∀ β, OrdinalIn r β → BoundedSubadditive N (smallSubsets h (T.obj β) I)) :
    ∃ C : Fin 2 → Set M, (∀ i, C i ∈ classes) ∧ IsPair h C (twoElementAlgebra N I S).fields ∧
      ¬ ∃ P p, IsPrecover h C (twoElementAlgebra N I S).fields P (linearization N (terminal h) I S).fields p :=
  no_precover_of_splitting N oi inf initial sub reps T larger inc
    (fun _ hi _ hj => orthogonal_of_coloring N oi inf initial sub reps T larger inc hj hi (bd _ hi))

end
end Cotorsion.GBC.BoundedGraph.Presheaf
