import WvpCpc.GBC.WilsonRelationMaps
import WvpCpc.GBC.WilsonStages

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
open PowerPresentation
noncomputable section

/-- Under WVP the pointed power structures at two closure stages have a homomorphism different from restriction. -/
theorem nontrivial_powerHom_of_modelWVP (hw : ModelWVP r classes) (N : NaturalNumbers h) (V : RankData h)
    {C : Set M} (hc : C ∈ classes) {f : M → M} (cf : h.ClassMap f) (fo : ∀ i, OrdinalIn r i → OrdinalIn r (f i)) :
    ∃ a b q, OrdinalIn r a ∧ OrdinalIn r b ∧ (∀ i, r i a → r (f i) a) ∧
      (∀ i, r i b → r (f i) b) ∧ PowerHom h N (V.level b) (V.level a) (V.cut hc b) (V.cut hc a) q ∧
      ∀ _ : r a b ∨ a = b, q ≠ N.restriction (V.level b) (V.level a) := by
  let A (a : M) := structureOn N (V.level a) (V.cut hc a)
  let maps (a b : M) := sortMaps N (N.restriction (V.level b) (V.level a))
  let π (a b : M) := (A b).extend (maps a b)
  have bond (a b : M) (oa : OrdinalIn r a) (ob : OrdinalIn r b) (ab : r a b ∨ a = b) :
      RelStructure.IsHom (A b) (A a) (maps a b) := by
    have H := N.restriction_hom (V.level_mono ob ab) (V.level_transitive oa) (V.cut_sub hc b)
    rw [V.cut_inter hc ob ab] at H
    exact relations_of_powerHom H
  have cs := sorts_class N V.level_class
  have cr := relations_class N V.level_class (V.cut_class hc)
  obtain ⟨a,b,g,oa,ob,ca,cb,H,ne⟩ := nontrivial_colored_of_modelWVP h hw cf fo (fun i => (A i).colored)
    (fun i => (A i).graph) (fun i => (A i).encode) (fun i => (A i).presents)
    (RelStructure.vertices_class (Z := A) cs cr) (RelStructure.edges_class (Z := A) cr) (RelStructure.colors_class (Z := A) cs cr)
    π (fun a b oa ob ab => RelStructure.extend_hom (bond a b oa ob ab))
  obtain ⟨p,P,matchP⟩ := RelStructure.restrict_hom H
  refine ⟨a,b,p 2,oa,ob,ca,cb,powerHom_of_relations P (V.cut_sub hc b),fun ab eq => ne ab ?_⟩
  have e : p = maps a b := (sortMaps_unique P).trans (congrArg (sortMaps N) eq)
  exact RelStructure.unique_graph H (RelStructure.extend_hom (bond a b oa ob ab)) (e ▸ matchP) (RelStructure.extend_matches (bond a b oa ob ab))

end
end Cotorsion.GBC.Wilson
