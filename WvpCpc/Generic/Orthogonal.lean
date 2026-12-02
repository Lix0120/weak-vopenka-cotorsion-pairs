import WvpCpc.Generic.StagePresentation
import WvpCpc.Generic.Fibers
import WvpCpc.Generic.RelModules
import WvpCpc.Precover.Support

namespace Cotorsion.Generic.Tower
open CategoryTheory Cardinal Set Opposite OneRing
universe u
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}} [hκ : Fact (ℵ₀ ≤ κ)]
variable (T : Tower arity κ) (i j : Ordinal.{u})

noncomputable abbrev basis (T : Tower arity κ) (i j : Ordinal.{u}) := (T.stageSets i j).pointedBasis (T.stageBase i j)

noncomputable def coordinates (s : SmallSets κ (T.obj j).Carrier) :
    corner (T.K i) (Stage.rep T j s) ≃+ (T.basis i j).Vec s :=
  (kernelComponent (T.family i) _).trans (Augmentation.kernelEquiv ((T.stageBase i j).val s)).symm.toAddEquiv

theorem coordinates_res {s t : SmallSets κ (T.obj j).Carrier} (h : s ≤ t)
    (x : corner (T.K i) (Stage.rep T j t)) :
    T.coordinates i j s (cornerPull (T.K i) (Stage.transition T j h) x) =
      (T.basis i j).push h (T.coordinates i j t x) := by
  change Augmentation.coordinates _ (kernelComponent _ _ (cornerPull _ _ x)).val = _
  rw [kernelComponent_res]
  exact (T.stageSets i j).coordinates_vectorRes (T.stageBase i j) h _

theorem hom_zero_of_sections (zero : ∀ s : (T.basis i j).linearSystem.Sections, ∀ c, s.val c = (0 : (T.basis i j).Vec c))
    (f : T.M j ⟶ T.K i) : f = 0 := by
  let F := T.presentation j
  let z := F.evaluate (T.K i) f.hom
  let b : (T.basis i j).linearSystem.Sections := ⟨fun s => T.coordinates i j s (z.val s),fun s t h => by
    change (T.basis i j).push h _ = _
    rw [← T.coordinates_res]
    exact congrArg (T.coordinates i j s) (z.prop s t h)⟩
  apply ModuleCat.hom_ext
  apply F.ext_inclusion
  intro s
  have he : T.coordinates i j s (z.val s) = 0 := zero b s
  exact congrArg Subtype.val ((T.coordinates i j s).injective (he.trans (map_zero _).symm))

theorem orthogonal_of_coordinates
    (lift : ∀ (U : InverseSets.{u,u} (SmallSets κ (T.obj j).Carrier))
      (e : ∀ s, U.obj s ≃ (T.basis i j).Vec s),
      (∀ {s t} (h : s ≤ t) (x y : U.obj t), e s (U.res h x) - e s (U.res h y) =
        (T.basis i j).push h (e t x - e t y)) → Nonempty U.Sections) :
    ExtOrth (T.M j) (T.K i) := by
  intro L J q w hE
  let F := T.presentation j
  let y := fun s => (F.fibers_nonempty q hE.moduleCat_surjective_g s).some
  let e := fun s => (F.fiberEquiv J hE (y s)).trans (T.coordinates i j s).toEquiv
  have he : ∀ {s t} (h : s ≤ t) (x v : (F.fibers q).obj t), e s ((F.fibers q).res h x) - e s ((F.fibers q).res h v) =
        (T.basis i j).push h (e t x - e t v) := by
    intro s t h x v
    change T.coordinates i j s (F.difference J hE _ (y s)) - T.coordinates i j s (F.difference J hE _ (y s)) =
      (T.basis i j).push h (T.coordinates i j t (F.difference J hE x (y t)) - T.coordinates i j t (F.difference J hE v (y t)))
    rw [← map_sub,← map_sub,F.difference_sub,F.difference_sub,F.difference_res]
    exact T.coordinates_res i j h _
  obtain ⟨z⟩ := lift (F.fibers q) e he
  exact ⟨F.sectionOfFiber z,F.sectionOfFiber_comp z⟩

end Cotorsion.Generic.Tower
