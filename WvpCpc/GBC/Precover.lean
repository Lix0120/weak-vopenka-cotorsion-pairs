import WvpCpc.GBC.Approximations
import WvpCpc.GBC.PullbackExtensions

namespace Cotorsion.GBC
open InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M} {X : Fields M}

namespace InternalModule

def IsPrecover (h : Model r classes) (C : Fin 2 → Set M) (R : RingFields M) (A X : Fields M) (p : M) :=
  IsModule h C R A ∧ code h A ∈ C 0 ∧ Linear h (R 0) A X p ∧
  ∀ V, IsModule h C R V → code h V ∈ C 0 → ∀ f, Linear h (R 0) V X f →
    ∃ g, Linear h (R 0) V A g ∧ ∀ x, r x (V 0) → h.value p (h.value g x) = h.value f x

/-- Each special A-precover is an A-precover. -/
theorem isPrecover_of_shortExact (ring : RingAxioms h R) (pair : IsPair h C R)
    {B A : Fields M} (hB : IsModule h C R B) (hA : IsModule h C R A) (hX : IsModule h C R X)
    (b : code h B ∈ C 1) (a : code h A ∈ C 0) {j p : M} (e : ShortExact h C R B A X j p) :
    IsPrecover h C R A X p := by
  have seq := (shortExact_iff h C).1 e
  refine ⟨hA,a,seq.right,?_⟩
  intro V hV v f hf
  exact lift_of_orthogonal h C ring ((isModule_iff_rightModule h C R _).1 hB)
    ((isModule_iff_rightModule h C R _).1 hA) ((isModule_iff_rightModule h C R _).1 hX)
    ((isModule_iff_rightModule h C R _).1 hV) ((pair.1 V hV).1 v B hB b) seq hf

end InternalModule

/-- Theorem 2.1, (2) ⇒ (3), for every ring and every right module in the model. -/
theorem exists_precover_of_satisfiesCPC (cp : SatisfiesCPC r classes) (cls : ∀ i, C i ∈ classes)
    (ring : RingAxioms h R) (pair : IsPair h C R) (hX : IsModule h C R X) :
    ∃ (A : Fields M) (p : M), IsPrecover h C R A X p := by
  obtain ⟨B,A,hB,hA,b,a,j,p,seq⟩ := ((satisfiesCPC_internal_iff h).1 cp C cls R ring pair X hX).1
  exact ⟨A,p,isPrecover_of_shortExact ring pair hB hA hX b a seq⟩

end Cotorsion.GBC
