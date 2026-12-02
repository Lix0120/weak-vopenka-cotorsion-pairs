import WvpCpc.GBC.PresheafKernels
import WvpCpc.GBC.PresheafCardinality
import WvpCpc.GBC.PrecoverBound
import WvpCpc.GBC.PresheafVanishing

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The splitting claim of §2 gives a cotorsion pair for which the cyclic module has no precover. -/
theorem no_precover_of_splitting (N : NaturalNumbers h) {I S : M} (oi : OrdinalIn r I)
    (inf : SubsetOf r N.set I) (initial : ∀ b, r b I → ∀ f, ¬ Injection h I b f)
    (sub : SubsetOf r S (objects h I))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C)
    (T : ReverseGraphSystem h)
    (larger : ∀ i, OrdinalIn r i → ∀ f, ¬ Injection h (h.first (T.obj i)) I f)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    (split : ∀ i (oi : OrdinalIn r i) j (oj : OrdinalIn r j), Orthogonal h (fun _ => ∅) (twoElementAlgebra N I S).fields
      (linearization N (injections _ (T.graph i oi)) I S).fields (augmentationKernel N I S (stage T I oj))) :
    ∃ C : Fin 2 → Set M, (∀ l, C l ∈ classes) ∧ IsPair h C (twoElementAlgebra N I S).fields ∧
      ¬ ∃ P p, IsPrecover h C (twoElementAlgebra N I S).fields P (linearization N (terminal h) I S).fields p := by
  obtain ⟨K,cK,ke⟩ := kernel_family N I S T
  obtain ⟨U,_,um⟩ := injections_family N I S T
  obtain ⟨E,_,em⟩ := stage_family N I S T
  have u (i : M) (oi : OrdinalIn r i) : U i = (linearization N (injections _ (T.graph i oi)) I S).fields := by
    obtain ⟨d,e,_⟩ := um i oi
    exact e.symm.trans (d.fields_unique _)
  have e (i : M) (oi : OrdinalIn r i) : E i = (linearization N (stage T I oi) I S).fields := by
    obtain ⟨d,e,_⟩ := em i oi
    exact e.symm.trans (d.fields_unique _)
  apply no_precover_of_cardinal (twoElementAlgebra_ring N I S) (rightModule N (terminal h) I S) U E K cK
  · intro i oi
    rw [u i oi]
    exact rightModule N _ I S
  · intro i oi
    rw [e i oi]
    exact rightModule N _ I S
  · intro i oi
    rw [ke i oi]
    exact (kernel_sequence N sub T oi).1
  · intro i oi
    rw [u i oi,e i oi,ke i oi]
    exact ⟨_,_,_,(kernel_sequence N sub T oi).2,(inclusion T I oi).moduleMap_linear N sub,inclusion_injective N sub T oi⟩
  · intro i oi j oj
    rw [u i oi,ke j oj]
    exact split i oi j oj
  · intro i hi
    rw [u i hi,ke i hi]
    exact fun _ => hom_injections_kernel_zero N oi inf initial sub reps T larger inc hi hi
  · intro B
    obtain ⟨i,oi,large⟩ := unbounded_modules N ⟨_,inf _ N.zero_mem⟩ sub (fun G g sm => (reps G g sm).exists) T B
    exact ⟨i,oi,u i oi ▸ large⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
