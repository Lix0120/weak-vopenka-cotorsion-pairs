import WvpCpc.GBC.RelationalPresentation
import WvpCpc.GBC.RelationalModuleFamilies
import WvpCpc.GBC.GameHull
import WvpCpc.GBC.PrecoverBound
import WvpCpc.GBC.Precover

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InternalModule InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

/-- The singleton inclusions give |Hβ| ≤ |Mβ|. -/
theorem vertices_in_module {κ b : M} (nonempty : ∃ s, r s κ) (ob : OrdinalIn r b) :
    CardLE h (h.first (T.obj b)) (((Presheaf.injections L (T.obj b)).linearization (T.category L κ)).fields 0) := by
  obtain ⟨s,ms⟩ := nonempty
  obtain ⟨D⟩ := T.stageCharts κ
  let F := Presheaf.injections L (T.obj b)
  let B := F.basis (T.objects κ)
  let k := TwoElementRing.coefficients N
  let S (x : M) := h.upair x x
  have cS : h.ClassMap S := NaturalNumbers.singleton_class h.classMap_id
  have mS {x : M} (mx : r x (h.first (T.obj b))) : r (S x) (BoundedGraph.smallSubsets h (T.obj b) κ) := by
    have single (y : M) (m : r y (S x)) : y=x := or_self_iff.1 (h.mem_upair.1 m)
    exact (BoundedGraph.mem_smallSubsets h).2 ⟨fun y my => (single y my).symm ▸ mx,
      CardLE.of_classMap (h.classMap_const s) (fun _ _ => ms) (fun y my z mz _ => (single y my).trans (single z mz).symm)⟩
  have keys : CardLE h (h.first (T.obj b)) B := by
    apply CardLE.of_classMap ((D.rep_class (h.classMap_const b) cS).pair h (D.inc_class (h.classMap_const b) cS))
    · intro x mx
      exact F.mem_basis.2 ⟨_,(D.spec ob (mS mx)).member,_,(L.mem_injections).2 (D.inc_hom ob (mS mx)),rfl⟩
    · intro x mx y my e
      have eq := (D.spec ob (mS mx)).range_eq.symm.trans ((congrArg h.range (h.opair_inj e).2).trans (D.spec ob (mS my)).range_eq)
      have mxs : r x (S x) := h.mem_upair.2 (Or.inl rfl)
      rw [eq] at mxs
      exact or_self_iff.1 (h.mem_upair.1 mxs)
  apply keys.trans
  exact CardLE.of_classMap (FreeModule.basis_class k (h.classMap_const B) h.classMap_id)
    (fun _ mx => FreeModule.basis_mem k mx) (fun _ mx _ _ e => FreeModule.basis_inj k (TwoElementRing.zero_ne_one h).symm mx e)

/-- The cotorsion-pair and cardinal argument in §3 after the Ext and Hom calculations. -/
theorem not_cpc_of_orthogonal {κ : M} (nonempty : ∃ s, r s κ)
    (orth : ∀ b, OrdinalIn r b → ∀ a, OrdinalIn r a →
      Orthogonal h (fun _ => ∅) (T.category L κ).algebra.fields
        ((Presheaf.injections L (T.obj b)).linearization (T.category L κ)).fields
        ((Presheaf.stage T a).augmentationKernel (T.category L κ)))
    (zero : ∀ b, OrdinalIn r b → ∀ f, Linear h ((T.category L κ).algebra.fields 0)
      ((Presheaf.injections L (T.obj b)).linearization (T.category L κ)).fields
      ((Presheaf.stage T b).augmentationKernel (T.category L κ)) f →
      ∀ x, r x (((Presheaf.injections L (T.obj b)).linearization (T.category L κ)).fields 0) →
        h.value f x=(Presheaf.stage T b).augmentationKernel (T.category L κ) 1) : ¬ SatisfiesCPC r classes := by
  let C := T.category L κ
  let U (b : M) := ((Presheaf.injections L (T.obj b)).linearization C).fields
  let E (a : M) := ((Presheaf.stage T a).linearization C).fields
  let K (a : M) := (Presheaf.stage T a).augmentationKernel C
  let Y := Presheaf.terminal L
  have big (B : M) : ∃ b, OrdinalIn r b ∧ ∀ f, ¬Injection h (U b 0) B f := by
    obtain ⟨bound,_,large⟩ := T.size_bound
    have ob := (large B).1
    refine ⟨bound B,ob,fun f ff => ?_⟩
    obtain ⟨_,i⟩ := T.vertices_in_module nonempty ob
    exact (large B).2 _ ob (Or.inr rfl) _ (i.then_inj ff)
  have result := no_precover_of_cardinal C.algebra_ring (Y.rightModule C) U E K (Presheaf.kernel_class T C)
    (fun b _ => (Presheaf.injections L (T.obj b)).rightModule C) (fun a _ => (Presheaf.stage T a).rightModule C)
    (fun _ oa => (Presheaf.kernel_sequence T κ oa).1)
    (fun b ob => ⟨_,_,_,(Presheaf.kernel_sequence T κ ob).2,(Presheaf.inclusion T b).moduleMap_linear C,Presheaf.inclusion_injective C T b⟩)
    orth zero big
  obtain ⟨A,cA,pair,fail⟩ := result
  intro cpc
  exact fail (exists_precover_of_satisfiesCPC cpc cA C.algebra_ring pair ((isModule_iff_rightModule h A _ _).2 (Y.rightModule C)))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
