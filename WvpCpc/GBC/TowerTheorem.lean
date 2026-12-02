import WvpCpc.GBC.GraphFreeLimit
import WvpCpc.GBC.GraphColimitHom
import WvpCpc.GBC.GraphGroupLifting
import WvpCpc.GBC.Corollary

namespace Cotorsion.GBC
open Wilson InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The almost-full functor from all internal graphs to the internal abelian groups. -/
theorem exists_almostFull_graph_functor (N : NaturalNumbers h) :
    ∃ E : GraphModuleFunctor h (InternalInteger.fields N), E.AlmostFull N := by
  obtain ⟨B,small,mono,lift⟩ := GroupRepresentation.exists_countable_functor N
  obtain ⟨S,sub,_,sk⟩ := skeleton h N.set
  obtain ⟨C⟩ := globalCharts sk
  obtain ⟨p,ip⟩ := N.product_injection
  have ne : ∃ x, r x N.set := ⟨_,N.zero⟩
  refine ⟨B.extension C sub N ip (InternalInteger.axioms N),fun X Y gx gy => ?_⟩
  exact B.homCoefficients_of_limit N C sub ip ne mono lift small gx gy
    ((C.chart X).free_limit sub gx gy (Coefficients.integer N) ne ip)

namespace InternalModule

/-- For every continuous ordinal-indexed tower of right R-modules, some successor bonding map has a section. -/
def TowerSections (h : Model r classes) (R : RingFields M) := ∀ T : OrdinalSystem h R, T.Continuous →
  ∃ a, OrdinalIn r a ∧ ∃ s, Linear h (R 0) (T.obj a) (T.obj (h.successor a)) s ∧
    ∀ x, r x (T.obj a 0) → h.value (T.map a (h.successor a)) (h.value s x)=x

end InternalModule

/-- Theorem 1.1 in GBC. Let T(R) be the tower assertion over R. Then WVP, (∀ R, T(R)), and $T(\mathbb{Z})$ are equivalent. -/
theorem theorem_1_1 (N : NaturalNumbers h) :
    (SatisfiesWVP r classes ↔ ∀ R : RingFields M, RingAxioms h R → TowerSections h R) ∧
    ((∀ R : RingFields M, RingAxioms h R → TowerSections h R) ↔ TowerSections h (InternalInteger.fields N)) := by
  let C : Fin 2 → Set M := fun _ => {x | x=x}
  have cc : ∀ i, C i ∈ classes := fun _ => h.classMap_id.equalizer h h.classMap_id
  have one_two (w : SatisfiesWVP r classes) (R : RingFields M) (_ : RingAxioms h R) : TowerSections h R := by
    intro T cont
    obtain ⟨a,oa,sec⟩ := T.exists_section_of_modelWVP ((satisfiesWVP_iff h).1 w) cont C
    exact ⟨a,oa,(hasSection_iff h C).1 sec⟩
  have two_three (w : ∀ R : RingFields M, RingAxioms h R → TowerSections h R) := w _ (InternalInteger.axioms N)
  have three_one (w : TowerSections h (InternalInteger.fields N)) : SatisfiesWVP r classes := by
    apply (satisfiesWVP_iff h).2
    by_contra no
    obtain ⟨E,full⟩ := exists_almostFull_graph_functor N
    obtain ⟨T,cont,none⟩ := E.continuous_no_sections full (InternalInteger.axioms N) (InternalInteger.zero_ne_one N) no cc
    obtain ⟨a,oa,split⟩ := w T cont
    exact none a oa ((hasSection_iff h C).2 split)
  exact ⟨⟨one_two,fun w => three_one (two_three w)⟩,⟨two_three,fun w => one_two (three_one w)⟩⟩

end
end Cotorsion.GBC
