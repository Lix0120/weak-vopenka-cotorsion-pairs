import WvpCpc.GBC.GraphSubgraphRestriction
import WvpCpc.GBC.GraphHomCoordinates

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule DirectFamily FreeModule InternalInteger.HomFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {I S : M}
variable (N : NaturalNumbers h) (B : ModuleFunctor h (InternalInteger.fields N) I) (C : GlobalCharts (h:=h) I S)
  (sub : SubsetOf r S (objects h I)) {p : M} (ip : Injection h (h.product N.set I) I p)
local notation "K" => Coefficients.integer N
local notation "R" => InternalInteger.fields N
local notation "E" => B.extension C sub N ip (InternalInteger.axioms N)
noncomputable section

include sub ip in
theorem homCoefficients_of_limit (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt) (small : B.AlmostFull N)
    {X Y : M} (gx : IsGraph r X) (gy : IsGraph r Y)
    (limit : ∀ z : M → M, h.ClassMap z → (C.chart X).CompatibleVectors (Y:=Y) K z →
      ∃! v, r v (Charts.coords K X Y) ∧ ∀ U, r U (smallSubsets h X I) →
        h.value (Charts.precomposeCoefficients K ((C.chart X).rep U) X Y ((C.chart X).inc U)) v=z U) :
    Nonempty ((E).HomCoefficients N X Y) := by
  let D := C.chart X
  let F := (E).arrowTable_linear N gx gy
  let act := combination N (graphHoms h X Y) ((E).obj X) ((E).obj Y) ((E).arrowTable N X Y)
  apply (E).homCoefficients_of_unique N gx gy
  intro f lf
  obtain ⟨z,cz,compat,ez⟩ := B.compatible_stage_coefficients N C sub ip ne mono lift small gx gy lf
  obtain ⟨v,⟨mv,rv⟩,uniq⟩ := limit z cz compat
  refine ⟨v,⟨mv,B.subgraph_jointly_epi N C sub ip gx (F.linear_combination ((E).module _ gx) ((E).module _ gy) mv).func lf.func ?_⟩,?_⟩
  · intro U mu
    have ga := D.rep_graph sub mu
    have gi := ((mem_graphInjections h).1 (D.inc_inj sub gx mu)).1
    exact ((E).combination_precompose N ga gx gy gi mv).trans ((congrArg _ (rv U mu)).trans (ez U mu))
  · rintro w ⟨mw,ew⟩
    apply uniq w ⟨mw,?_⟩
    intro U mu
    have ga := D.rep_graph sub mu
    have gi := ((mem_graphInjections h).1 (D.inc_inj sub gx mu)).1
    have pw := h.value_mem (map_linear K (precompose_function h ga gy gi)).func mw
    let b : Vector K (graphHoms h (D.rep U) Y) := ⟨_,pw⟩
    let c : Vector K (graphHoms h (D.rep U) Y) := ⟨z U,compat.1 U mu⟩
    apply congrArg Subtype.val (B.countable_source_injective N C sub ip mono small (sub _ (D.chart U mu).member) gy b c ?_)
    exact ((E).combination_precompose N ga gx gy gi mw).symm.trans
      ((congrArg (h.compose ((E).map (D.rep U) X (D.inc U))) ew).trans (ez U mu).symm)

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
