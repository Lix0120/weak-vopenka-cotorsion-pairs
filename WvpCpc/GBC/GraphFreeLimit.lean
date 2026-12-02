import WvpCpc.GBC.GraphFreeLift
import WvpCpc.GBC.GraphSeparatingStage

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H Y : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I))
variable (gH : IsGraph r H) (gY : IsGraph r Y) (k : Coefficients h)
noncomputable section

include sub gH gY in
theorem eq_of_restrictions {p v w : M} (ne : ∃ i, r i I) (ip : Injection h (h.product k.naturals.set I) I p) (mv : r v (coords k H Y)) (mw : r w (coords k H Y))
    (agree : ∀ U, r U (smallSubsets h H I) → h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) v=
      h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) w) : v=w := by
  let a : Vector k (graphHoms h H Y) := ⟨v,mv⟩
  let b : Vector k (graphHoms h H Y) := ⟨w,mw⟩
  let d := a-b
  let F := support k (graphHoms h H Y) d.1
  have valid (f : M) (mf : r f F) := (mem_graphHoms h).1 ((mem_support k).1 mf).1
  obtain ⟨n,mn,t,injt⟩ := support_finite k d.2
  have bound : CardLE h F k.naturals.set := (show CardLE h F n from ⟨t,injt⟩).trans (CardLE.of_subset (k.naturals.ordinal.1 _ mn))
  obtain ⟨U,mu,inj⟩ := D.separating_stage k.naturals ne ip valid bound
  have gi := ((mem_graphInjections h).1 (D.inc_inj sub gH mu)).1
  have ff := precompose_function h (D.rep_graph sub mu) gY gi
  have eq : push k ff a=push k ff b := Subtype.ext (agree U mu)
  have dz : push k ff d=0 := (map_sub _ a b).trans (sub_eq_zero.mpr eq)
  have zero := eq_zero_of_injective_on_support k ff d (fun f mf g mg e => inj f mf g mg
    ((precompose_value h (valid f mf)).symm.trans (e.trans (precompose_value h (valid g mg))))) dz
  exact congrArg Subtype.val (sub_eq_zero.mp zero)

include sub gH gY in
/-- The free module on the graph maps is the inverse limit under restriction to the small induced subgraphs. -/
theorem free_limit {p : M} (ne : ∃ i, r i I) (ip : Injection h (h.product k.naturals.set I) I p)
    (z : M → M) (cz : h.ClassMap z) (Z : D.CompatibleVectors (Y:=Y) k z) :
    ∃! v, r v (coords k H Y) ∧ ∀ U, r U (smallSubsets h H I) →
      h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) v=z U := by
  obtain ⟨v,mv,ev⟩ := D.exists_vector_of_restrictions sub gH gY k cz ne ip Z
  exact ⟨v,⟨mv,ev⟩,fun w ⟨mw,ew⟩ => D.eq_of_restrictions sub gH gY k ne ip mw mv
    (fun U mu => (ew U mu).trans (ev U mu).symm)⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
