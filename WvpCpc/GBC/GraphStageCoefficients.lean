import WvpCpc.GBC.GraphCoefficientClasses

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
theorem stage_coefficients (ne : ∃ d, r d I) (mono : B.PreservesInjections) (lift : B.LiftsAt) (small : B.AlmostFull N)
    {X Y f : M} (gx : IsGraph r X) (gy : IsGraph r Y) (lf : Linear h (R 0) ((E).obj X) ((E).obj Y) f) :
    ∃ z : M → M, h.ClassMap z ∧ ∀ U, r U (smallSubsets h X I) →
      let A := (C.chart X).rep U
      r (z U) (coefficients K (graphHoms h A Y)) ∧
        combination N (graphHoms h A Y) ((E).obj A) ((E).obj Y) ((E).arrowTable N A Y) (z U) =
          h.compose ((E).map A X ((C.chart X).inc U)) f := by
  let D := C.chart X
  let T (u v : M) := r v (coefficients K (graphHoms h (D.rep u) Y)) ∧
    combination N (graphHoms h (D.rep u) Y) ((E).obj (D.rep u)) ((E).obj Y) ((E).arrowTable N (D.rep u) Y) v =
      h.compose ((E).map (D.rep u) X (D.inc u)) f
  have crep := h.classMap_first.comp h D.rep_class
  have choms := classMap_graphHoms h crep (h.classMap_const Y)
  have ce : h.ClassMap (fun t => (E).map (D.rep (h.first t)) X (D.inc (h.first t))) :=
    (crep.pair h ((h.classMap_const X).pair h (h.classMap_first.comp h D.inc_class))).comp h (E).arrow_class
  have ct : {t | T (h.first t) (h.second t)} ∈ classes := h.class_conj
    (h.classMap_second.membership h (choms.comp h (carrier_class N R)))
    ((combination_params N choms ((E).arrowTable_params N crep (h.classMap_const Y)) (crep.comp h ((E).obj_class 0))
      (fun k => h.classMap_const ((E).obj Y k)) h.classMap_second).equalizer h (h.classMap_compose ce (h.classMap_const f)))
  obtain ⟨z,cz,ez⟩ := h.choiceMap ct
  have rel (u v : M) : Rel r {t | T (h.first t) (h.second t)} u v ↔ T u v := by simp [h.rel_iff]
  refine ⟨z,cz,fun U mu => (rel _ _).1 (ez U ?_)⟩
  have ma := sub _ (D.chart U mu).member
  have ga := D.rep_graph sub mu
  have gi := ((mem_graphInjections h).1 (D.inc_inj sub gx mu)).1
  have l := (E).linear _ _ _ ga gx gi
  obtain ⟨v,mv,ev⟩ := B.countable_source_surjective N C sub ip ne mono lift small ma gy (l.compose h ((E).module _ ga) lf)
  exact ⟨v,(rel _ _).2 ⟨mv,ev⟩⟩

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
