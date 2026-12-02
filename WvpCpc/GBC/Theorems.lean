import WvpCpc.GBC.ExtensionMaps
import WvpCpc.OneRing.Theorem

namespace Cotorsion.GBC
open Cardinal OneRing
universe u

/-- By Corollary 1.2, WVP in the full class model gives CPC for each collection of classes in the material universe. -/
theorem corollary_1_2 (w : ModelWVP MaterialMem (Set.univ : Set (Set ZFSet.{u})))
    (classes : Set (Set ZFSet.{u})) : ModelCPC classes :=
  modelCPC_of_cpc classes (Cotorsion.corollary_1_2 (full_modelWVP_iff.1 w))

/-- Corollary 1.2 for expansions by arbitrary class parameters. -/
theorem corollary_1_2_all_generated
    (w : ∀ D : Set ZFSet.{u}, ModelWVP MaterialMem (generatedClasses {D}))
    (A B : Set ZFSet.{u}) : ModelCPC (generatedClasses {A,B}) :=
  cpc_iff_modelCPC_all_generated.1 (Cotorsion.corollary_1_2 (weakVopenka_iff_all_generated.2 w)) A B

/-- The WVP–CPC equivalence of Theorem 2.1 in the full class model, under its coloring hypothesis. -/
theorem theorem_2_1 (κ : Cardinal.{u}) (hκ : ℵ₁ ≤ κ)
    (hc : ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c) :
    ModelWVP MaterialMem (Set.univ : Set (Set ZFSet.{u})) ↔ ModelCPC (Set.univ : Set (Set ZFSet.{u})) :=
  full_modelWVP_iff.trans ((Cotorsion.theorem_2_1 κ hκ hc).1.trans full_modelCPC_iff.symm)

/-- Corollary 1.2 for the two-sorted WVP and CPC sentences in the full material model. -/
theorem satisfiesCPC_of_full_satisfiesWVP
    (w : SatisfiesWVP MaterialMem (Set.univ : Set (Set ZFSet.{u})))
    {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) : SatisfiesCPC MaterialMem classes :=
  (satisfiesCPC_iff h).2 (corollary_1_2 ((satisfiesWVP_iff full_model).1 w) classes)

end Cotorsion.GBC
