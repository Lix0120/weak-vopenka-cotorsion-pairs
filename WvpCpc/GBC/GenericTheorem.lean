import WvpCpc.GBC.RelationalSplitting
import WvpCpc.GBC.RelationalHomZero
import WvpCpc.GBC.RelationalPrecover

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

/-- The splitting claim of Theorem 3.1 for all ordinal pairs. -/
theorem stage_orthogonal
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) :
    let C := T.category L N.omegaOne
    Orthogonal h (fun _ => ∅) C.algebra.fields ((Presheaf.injections L (T.obj b)).linearization C).fields
      ((Presheaf.stage T a).augmentationKernel C) := by
  obtain ⟨D⟩ := T.stageCharts N.omegaOne
  let P := D.atStage ob
  exact P.orthogonal_of_affine_sections (Presheaf.stage T a) (T.distinguished_mem oa ob)
    (fun tr => (P.affine_unique_section oa rfl inc tr).exists)

/-- Hom(Mβ,Kα) = 0 for all ordinal pairs in the thinned system. -/
theorem stage_hom_zero
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {a b f : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) :
    let C := T.category L N.omegaOne
    let U := ((Presheaf.injections L (T.obj b)).linearization C).fields
    let K := (Presheaf.stage T a).augmentationKernel C
    Linear h (C.algebra.fields 0) U K f → ∀ x, r x (U 0) → h.value f x=K 1 := by
  obtain ⟨D⟩ := T.stageCharts N.omegaOne
  let P := D.atStage ob
  exact P.hom_zero_of_coordinates (Presheaf.stage T a) (T.distinguished_mem oa ob) (P.coordinate_vanishing oa rfl inc)

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem

namespace Cotorsion.GBC
open Wilson RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- Theorem 3.1. CPC implies generic weak Vopěnka for every set-sized relational language. -/
theorem theorem_3_1 (N : NaturalNumbers h) (cpc : SatisfiesCPC r classes) : GenericWVP N := by
  intro L
  refine ⟨fun T => ?_⟩
  obtain ⟨U,_,inc⟩ := T.thin N.omegaOne
  exact U.not_cpc_of_orthogonal ⟨N.set,N.omega_mem_omegaOne⟩
    (fun _ ob _ oa => U.stage_orthogonal inc oa ob)
    (fun _ ob _ => U.stage_hom_zero inc ob ob) cpc

end Cotorsion.GBC
