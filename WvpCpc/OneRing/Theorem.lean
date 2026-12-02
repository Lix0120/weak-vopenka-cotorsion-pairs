import WvpCpc.OneRing.Fibers
import WvpCpc.OneRing.Components
import WvpCpc.OneRing.Gluing
import WvpCpc.Precover.Support
import WvpCpc.Precover.ComparablePairs
import WvpCpc.Completeness.CPC

namespace Cotorsion.OneRing
open CategoryTheory Set Classical Cardinal
universe u
variable {κ : Cardinal.{u}} [hκ : Fact (ℵ₀ ≤ κ)]

namespace GraphTower
variable (T : GraphTower κ) (i j : Ordinal.{u})

noncomputable abbrev basis := (T.stageSets i j).pointedBasis (T.stageBase i j)

noncomputable def localCoordinates (s : SmallSets κ (T.obj j).Vertex) :
    corner (T.K i) (Stage.rep (T.obj j) s) ≃+ (T.basis i j).Vec s :=
  (T.kernelComponent i _).trans (Augmentation.kernelEquiv ((T.stageBase i j).val s)).symm.toAddEquiv

theorem localCoordinates_res {s t : SmallSets κ (T.obj j).Vertex} (h : s ≤ t)
    (x : corner (T.K i) (Stage.rep (T.obj j) t)) :
    T.localCoordinates i j s (cornerPull (T.K i) (Stage.transition _ h) x) =
      (T.basis i j).push h (T.localCoordinates i j t x) := by
  change Augmentation.coordinates _ (T.kernelComponent i _ (cornerPull _ _ x)).val = _
  rw [T.kernelComponent_res]
  exact (T.stageSets i j).coordinates_vectorRes (T.stageBase i j) h _

theorem zero_sections (s : (T.basis i j).linearSystem.Sections) (c : SmallSets κ (T.obj j).Vertex) :
    s.val c = (0 : (T.basis i j).Vec c) :=
  (T.basis i j).linear_sections_zero (upper_nat hκ.out) (T.noPoint i j) s c

/-- Equation (1) in the proof of Theorem 2.1. -/
theorem hom_zero (f : M κ (T.obj j) ⟶ T.K i) : f = 0 := by
  let z := evaluation (T.obj j) (T.K i) f.hom
  let b : (T.basis i j).linearSystem.Sections := ⟨fun s => T.localCoordinates i j s (z.val s),fun s t h => by
    change (T.basis i j).push h _ = _
    rw [← T.localCoordinates_res]
    exact congrArg (T.localCoordinates i j s) (z.prop s t h)⟩
  apply ModuleCat.hom_ext
  apply hom_ext_inclusion
  intro s
  have h : T.localCoordinates i j s (z.val s) = 0 := T.zero_sections i j b s
  have he := (T.localCoordinates i j s).injective (h.trans (map_zero _).symm)
  exact congrArg Subtype.val he

variable {L : ModuleCat.{u} (R κ)ᵐᵒᵖ} (J : T.K i ⟶ L) (q : L ⟶ M κ (T.obj j)) {w : J ≫ q = 0}
    (hE : (ShortComplex.mk J q w).ShortExact)

include hE in
theorem unique_fiber_section (hc : BoundedSubadditive (SmallSets κ (T.obj j).Vertex)) :
    Nonempty (Unique (fibers q).Sections) := by
  let y := fun s => (fibers_nonempty q hE.moduleCat_surjective_g s).some
  let e := fun s => (fiberEquiv J hE (y s)).trans (T.localCoordinates i j s).toEquiv
  apply (fibers q).section_of_coordinates (T.basis i j) hc (T.zero_sections i j) e
  intro s t h x v
  change T.localCoordinates i j s (difference J hE _ (y s)) - T.localCoordinates i j s (difference J hE _ (y s)) =
    (T.basis i j).push h (T.localCoordinates i j t (difference J hE x (y t)) - T.localCoordinates i j t (difference J hE v (y t)))
  rw [← map_sub,← map_sub,difference_sub,difference_sub,difference_res,T.localCoordinates_res]

include hE in
theorem unique_section (hc : BoundedSubadditive (SmallSets κ (T.obj j).Vertex)) :
    ∃! s : M κ (T.obj j) ⟶ L, s ≫ q = 𝟙 _ := by
  obtain ⟨u⟩ := T.unique_fiber_section i j J q hE hc
  let z := u.default
  refine ⟨sectionOfFiber z,sectionOfFiber_comp z,?_⟩
  intro t ht
  let v := evaluation (T.obj j) L t.hom
  let f : (fibers q).Sections := ⟨fun s => ⟨v.val s,DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp ht) (inclusionVector _ s)⟩,
    fun s t h => Subtype.ext (v.prop s t h)⟩
  have he : f = z := u.uniq f
  apply ModuleCat.hom_ext
  apply hom_ext_inclusion
  intro s
  change t (inclusionVector _ s) = fromSection _ (inclusionVector _ s)
  rw [fromSection_inclusion]
  exact congrArg (fun w : (fibers q).Sections => (w.val s).val.val) he

theorem M_orthogonal (hc : BoundedSubadditive (SmallSets κ (T.obj j).Vertex)) :
    ExtOrth (M κ (T.obj j)) (T.K i) := by
  intro L J q w hE
  exact (T.unique_section i j J q hE hc).exists

end GraphTower
end OneRing

open OneRing Cardinal
/-- Theorem 2.1 (3) ⇒ (1). -/
theorem theorem_2_1_three_implies_one (κ : Cardinal.{u}) (hκ : ℵ₁ ≤ κ)
    (hc : ∀ X : Type u, κ < #X → BoundedSubadditive (SmallSets κ X)) :
    PrecoverKbar κ → WeakVopenka.{u} := by
  classical
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_lt_aleph_one.le.trans hκ⟩
  intro hp
  by_contra hn
  obtain ⟨T⟩ := graphTower_of_not_wvp κ hn
  exact T.not_precover Fact.out (fun i j => T.M_orthogonal i j (hc _ (T.large j))) (fun i => T.hom_zero i i) hp

/-- The three equivalent statements of Theorem 2.1 for the ring Rκ and its cyclic module. -/
theorem theorem_2_1 (κ : Cardinal.{u}) (hκ : ℵ₁ ≤ κ)
    (hc : ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c) :
    (WeakVopenka.{u} ↔ CPC.{u,u}) ∧ (CPC.{u,u} ↔ PrecoverKbar κ) := by
  have h12 := corollary_1_2.{u}
  have h23 : CPC.{u,u} → PrecoverKbar κ := fun h A B hp => exists_precover_of_cpc h (R κ) A B hp (kbar κ)
  have h31 := theorem_2_1_three_implies_one κ hκ (fun X h => (boundedSubadditive_iff _).mpr (hc X h))
  exact ⟨⟨h12,h31 ∘ h23⟩,⟨h23,h12 ∘ h31⟩⟩

end Cotorsion
