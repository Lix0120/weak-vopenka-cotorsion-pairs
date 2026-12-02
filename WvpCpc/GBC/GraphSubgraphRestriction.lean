import WvpCpc.GBC.GraphStageCoefficients
import WvpCpc.GBC.GraphCombinationRestriction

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
theorem subgraph_jointly_epi {X Z f g : M} (gx : IsGraph r X)
    (lf : IsFunction r ((E).obj X 0) Z f) (lg : IsFunction r ((E).obj X 0) Z g)
    (eq : ∀ U, r U (smallSubsets h X I) → let A := (C.chart X).rep U
      h.compose ((E).map A X ((C.chart X).inc U)) f=h.compose ((E).map A X ((C.chart X).inc U)) g) : f=g := by
  let D := B.stages C
  apply h.function_ext lf lg
  intro z mz
  obtain ⟨U,mu,x,mx,rfl⟩ := D.mem_colimit.1 mz
  have ma := sub _ ((C.chart X).chart U mu).member
  have ga := (C.chart X).rep_graph sub mu
  have gi := ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx mu)).1
  have li := (E).linear _ _ _ ga gx gi
  have lc := (B.comparison_spec C sub N ip ma).1
  obtain ⟨v,mv,ev⟩ := (B.comparison_bijection C sub N ip ma).2.onto x mx
  let A := (C.chart X).rep U
  let i := (E).map A X ((C.chart X).inc U)
  have ei : h.value i v=D.ι X U x := (congrArg (fun t => h.value t v) (B.comparison_leg C sub N ip gx mu).symm).trans
    ((h.compose_value lc.func mv).trans ((congrArg (h.value (D.leg X U)) ev).trans (D.leg_value mx)))
  rw [← ei]
  exact (h.compose_value li.func mv).symm.trans ((congrArg (fun t => h.value t v) (eq U mu)).trans (h.compose_value li.func mv))

include sub ip in
theorem compatible_stage_coefficients (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt) (small : B.AlmostFull N)
    {X Y f : M} (gx : IsGraph r X) (gy : IsGraph r Y) (lf : Linear h (R 0) ((E).obj X) ((E).obj Y) f) :
    ∃ z : M → M, h.ClassMap z ∧ (C.chart X).CompatibleVectors (Y:=Y) K z ∧ ∀ U, r U (smallSubsets h X I) →
      let A := (C.chart X).rep U
      combination N (graphHoms h A Y) ((E).obj A) ((E).obj Y) ((E).arrowTable N A Y) (z U) =
        h.compose ((E).map A X ((C.chart X).inc U)) f := by
  let D := C.chart X
  obtain ⟨z,cz,ez⟩ := B.stage_coefficients N C sub ip ne mono lift small gx gy lf
  refine ⟨z,cz,⟨fun U mu => (ez U mu).1,?_⟩,fun U mu => (ez U mu).2⟩
  intro U mu V mv uv
  have ga := D.rep_graph sub mu
  have gb := D.rep_graph sub mv
  have gr := D.res_hom sub gx mu mv uv
  have gi := ((mem_graphInjections h).1 (D.inc_inj sub gx mv)).1
  have lr := (E).linear _ _ _ ga gb gr
  have li := (E).linear _ _ _ gb gx gi
  have ma := h.value_mem (map_linear K (precompose_function h ga gy gr)).func (ez V mv).1
  have eq := (E).combination_precompose N ga gb gy gr (ez V mv).1
  have same : h.compose ((E).map (D.rep U) (D.rep V) (D.res U V)) ((E).map (D.rep V) X (D.inc V))=
      (E).map (D.rep U) X (D.inc U) := ((E).comp _ _ _ _ _ ga gb gx gr gi).trans (congrArg ((E).map (D.rep U) X) (D.res_inc sub gx mu mv uv))
  let v : Vector K (graphHoms h (D.rep U) Y) := ⟨_,ma⟩
  let w : Vector K (graphHoms h (D.rep U) Y) := ⟨z U,(ez U mu).1⟩
  apply congrArg Subtype.val (B.countable_source_injective N C sub ip mono small (sub _ (D.chart U mu).member) gy v w ?_)
  exact eq.symm.trans ((congrArg (h.compose ((E).map (D.rep U) (D.rep V) (D.res U V))) (ez V mv).2).trans
    ((Model.compose_assoc_values lr.func li.func lf.func).symm.trans ((congrArg (fun a => h.compose a f) same).trans (ez U mu).2.symm)))

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
