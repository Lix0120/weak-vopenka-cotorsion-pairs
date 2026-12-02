import WvpCpc.Completeness.ExtensionTower
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import WvpCpc.Tower.Cofiltration
import WvpCpc.Transfer.Salce
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

namespace Cotorsion
open CategoryTheory CategoryTheory.Limits Order
universe u
noncomputable section

/-- Corollary 1.2. Weak Vopěnka's principle gives completeness of every
cotorsion pair of right modules at the same universe level. -/
theorem corollary_1_2 (wvp : WeakVopenka.{u}) : CPC.{u,u} := by
  intro R _ A B hAB
  apply complete_of_precovers hAB
  intro M
  obtain ⟨P,T,η,rfl,hA,hlim,hstep⟩ := stopped_extensionTower (theorem_1_1_one_implies_two wvp) hAB M
  let p := T.map (Ordinal.zero_le η)
  let i := LinearMap.ker p |>.subtype
  have hs (α : Ordinal.{u}) : Function.Surjective (T.map (le_succ α)) := by
    obtain ⟨K,j,w,hK,he⟩ := hstep α
    exact he.moduleCat_surjective_g
  have hepi := bonding_surjective T hlim hs (Ordinal.zero_le η)
  let f : ModuleCat.of Rᵐᵒᵖ (LinearMap.ker p) ⟶ P η := ModuleCat.ofHom i
  let g : P η ⟶ P 0 := ModuleCat.ofHom p
  have w : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => x.2)
  refine ⟨_,_,f,g,w,kernelClass_of_continuous_tower T hlim hAB hstep η,hA,?_⟩
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    exact Submodule.range_subtype _
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr hepi

/-- Theorem 2.1, (1) implies (2). -/
theorem theorem_2_1_one_implies_two : WeakVopenka.{u} → CPC.{u,u} := corollary_1_2

end
end Cotorsion
