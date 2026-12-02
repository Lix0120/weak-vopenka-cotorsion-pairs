import WvpCpc.GBC.SubgraphFactorization
import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem smallSubsets_class (I : M) : h.ClassMap (fun H => smallSubsets h H I) := by
  have c := h.exists_class (P:=fun U f => Injection h (h.second U) I f) (ModelOps.injection_class h
    (h.classMap_first.comp h h.classMap_second) (h.classMap_const _) h.classMap_second)
  let A (H : M) := h.classSection c H (h.powerSet (h.first H))
  have ca : h.ClassMap A := h.classMap_classSection c h.classMap_id (h.classMap_first.comp h (power_class (h:=h)))
  have eq : A=fun H => smallSubsets h H I := by
    funext H
    exact h.extensional _ _ (fun U => by simp only [A,h.mem_classSection,h.mem_powerSet,Set.mem_setOf_eq,h.second_pair,mem_smallSubsets])
  exact eq ▸ ca

structure GlobalCharts (I S : M) where
  chart : ∀ H, Charts (h:=h) H I S
  rep_class : ∀ {H U : M → M}, h.ClassMap H → h.ClassMap U → h.ClassMap (fun p => (chart (H p)).rep (U p))
  inc_class : ∀ {H U : M → M}, h.ClassMap H → h.ClassMap U → h.ClassMap (fun p => (chart (H p)).inc (U p))
  back_class : ∀ {H U : M → M}, h.ClassMap H → h.ClassMap U → h.ClassMap (fun p => (chart (H p)).back (U p))

private theorem charts_class {H U K f g : M → M} (S : M) (ch : h.ClassMap H) (cu : h.ClassMap U)
    (ck : h.ClassMap K) (cf : h.ClassMap f) (cg : h.ClassMap g) :
    {p | Chart (h:=h) S (H p) (U p) (K p) (f p) (g p)} ∈ classes := by
  have cH := inducedGraph_class h ch cu
  have d := h.class_conj (ck.membership h (h.classMap_const S)) (h.class_conj (cf.membership h (classMap_graphHoms h ck cH))
    (h.class_conj (cg.membership h (classMap_graphHoms h cH ck)) (h.class_conj
      ((h.classMap_compose cf cg).equalizer h ((ck.comp h h.classMap_first).comp h h.classMap_identity))
      ((h.classMap_compose cg cf).equalizer h (cu.comp h h.classMap_identity)))))
  convert d using 1
  ext p
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,mem_graphHoms]
  exact ⟨fun c => ⟨c.member,c.forward,c.back,c.left,c.right⟩,fun ⟨m,f,g,l,rr⟩ => ⟨m,f,g,l,rr⟩⟩

/-- One class of choices for the representatives of all induced subgraphs of size at most |I|. -/
theorem globalCharts {I S : M} (sk : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! K, r K S ∧ Isomorphic h G K) :
    Nonempty (GlobalCharts (h:=h) I S) := by
  let A := {p | Chart (h:=h) S (h.first (h.first p)) (h.second (h.first p)) (h.first (h.second p))
    (h.first (h.second (h.second p))) (h.second (h.second (h.second p)))}
  have c : A ∈ classes := charts_class S (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second)
    (h.classMap_second.comp h h.classMap_first) ((h.classMap_second.comp h h.classMap_second).comp h h.classMap_first)
    ((h.classMap_second.comp h h.classMap_second).comp h h.classMap_second)
  obtain ⟨t,ct,pick⟩ := h.choiceMap c
  have rel (H U q : M) : Rel r A (h.opair H U) q ↔ Chart (h:=h) S H U (h.first q) (h.first (h.second q)) (h.second (h.second q)) := by simp [A,h.rel_iff]
  have cp {H U : M → M} (ch : h.ClassMap H) (cu : h.ClassMap U) := (ch.pair h cu).comp h ct
  let cH (H : M) : Charts (h:=h) H I S := {
    rep := fun U => h.first (t (h.opair H U))
    inc := fun U => h.first (h.second (t (h.opair H U)))
    back := fun U => h.second (h.second (t (h.opair H U)))
    rep_class := (cp (h.classMap_const H) h.classMap_id).comp h h.classMap_first
    inc_class := ((cp (h.classMap_const H) h.classMap_id).comp h h.classMap_second).comp h h.classMap_first
    back_class := ((cp (h.classMap_const H) h.classMap_id).comp h h.classMap_second).comp h h.classMap_second
    chart := fun U hu => by
      obtain ⟨D⟩ := charts sk H
      apply (rel H U _).1 (pick _ ?_)
      refine ⟨h.opair (D.rep U) (h.opair (D.inc U) (D.back U)),(rel _ _ _).2 ?_⟩
      simpa only [h.first_pair,h.second_pair] using D.chart _ hu }
  exact ⟨⟨cH,fun ch cu => (cp ch cu).comp h h.classMap_first,
    fun ch cu => ((cp ch cu).comp h h.classMap_second).comp h h.classMap_first,
    fun ch cu => ((cp ch cu).comp h h.classMap_second).comp h h.classMap_second⟩⟩

end
end Cotorsion.GBC.BoundedGraph
