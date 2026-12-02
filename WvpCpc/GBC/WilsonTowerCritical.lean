import WvpCpc.GBC.WilsonTowerBounds
import WvpCpc.GBC.WilsonKunen

namespace Cotorsion.GBC.Wilson.TowerHistory
open InternalModule InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The local elementary embedding from WVP fixes the scalars and every member of each module below the critical point. -/
theorem embedding_at_nodes (s : M) {g : M → M} (hg : h.ClassMap g)
    (X : M → Fields M) (row : M → M) (nodes : ∀ i, OrdinalIn r i → g i = node h (X i) (row i))
    (hw : ModelWVP r classes) :
    ∃ (K : RankData h) (V W j κ δ : M), LocalEmbedding h V W j ∧ OrdinalIn r κ ∧ κ ≠ h.emptySet ∧
      h.successor (h.unionSet κ) ≠ κ ∧ r κ (h.value j κ) ∧ (∀ i, r i κ → h.value j i = i) ∧
      OrdinalIn r δ ∧ δ ≠ h.emptySet ∧ (∀ i, r i δ → r (h.successor i) δ) ∧ r (K.level δ) V ∧
      r (TowerHistory.history h s hg κ) (K.level δ) ∧
      SubsetOf r (TowerHistory.history h s hg (h.successor κ)) (h.value j (TowerHistory.history h s hg κ)) ∧
      (∀ x, r x s → h.value j x = x) ∧ ∀ i, r i κ → ∀ x, r x (X i 0) → h.value j x = x := by
  obtain ⟨K⟩ := rankData_exists h
  obtain ⟨B,bc,bo,small⟩ := kunen_bound K
  obtain ⟨V,W,j,κ,δ,J,ok,ne,lim,jk,fi,od,dn,closed,du,hv,sub,st,fix⟩ :=
    TowerHistory.fixed_elements_of_bound K s hg bc hw bo small
  let γ := TowerHistory.height K s hg κ
  have og : OrdinalIn r γ := K.ordinal _
  have tr := K.level_transitive og
  have hist := TowerHistory.history_mem_height K s hg κ
  have payload {i : M} (hi : r i κ) : r (h.opair s (g i)) (K.level γ) ∧
      r (h.opair s (g i)) V := by
    have ent := (TowerHistory.mem_history h s hg).2 ⟨i,(h.mem_successor _ _).2 (Or.inr hi),rfl⟩
    exact ⟨(pair_parts_mem tr (tr _ hist _ ent)).2,(pair_parts_mem J.source (J.source _ (J.source _ du _ hv) _ ent)).2⟩
  have zκ := h.empty_mem_ordinal ok ne
  refine ⟨K,V,W,j,κ,δ,J,ok,ne,lim,jk,fi,od,dn,closed,du,hv,sub,fix _ (pair_parts_mem tr (payload zκ).1).1 (st _ zκ).1,?_⟩
  intro i hi
  have oi := Model.ordinal_mem ok hi
  have eq := nodes i oi
  have mem := (pair_parts_mem tr (payload hi).1).2
  have iu := (pair_parts_mem J.source (payload hi).2).2
  have fixed := (st i hi).2
  rw [eq] at mem iu fixed
  exact fix _ (pair_parts_mem tr (pair_parts_mem tr (pair_parts_mem tr mem).1).1).1 (J.fixed_carrier iu fixed)

end
end Cotorsion.GBC.Wilson.TowerHistory

namespace Cotorsion.GBC.InternalModule.Diagram.IsRecursion
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
noncomputable section

/-- The local elementary embedding from WVP fixes the scalars and every member of every earlier module. -/
theorem embedding_at_critical_point (hw : ModelWVP r classes) (hX : RightModule h R X₀) :
    ∃ (K : RankData h) (V W j κ δ : M), LocalEmbedding h V W j ∧ OrdinalIn r κ ∧ κ ≠ h.emptySet ∧
      h.successor (h.unionSet κ) ≠ κ ∧ r κ (h.value j κ) ∧ (∀ i, r i κ → h.value j i = i) ∧
      OrdinalIn r δ ∧ δ ≠ h.emptySet ∧ (∀ i, r i δ → r (h.successor i) δ) ∧ r (K.level δ) V ∧
      r (TowerHistory.history h (R 0) T.nodeMap_class κ) (K.level δ) ∧
      SubsetOf r (TowerHistory.history h (R 0) T.nodeMap_class (h.successor κ)) (h.value j (TowerHistory.history h (R 0) T.nodeMap_class κ)) ∧
      (∀ x, r x (R 0) → h.value j x = x) ∧ ∀ i, r i κ → ∀ x, r x (towerObject h G i 0) → h.value j x = x := by
  apply TowerHistory.embedding_at_nodes (R 0) T.nodeMap_class (towerObject h G) (towerRow h G) _ hw
  intro i oi
  have n := T.node_rel hX oi
  exact (T.stages i oi).1.unique (h.classValue_rel ⟨_,n⟩) n

end
end Cotorsion.GBC.InternalModule.Diagram.IsRecursion
