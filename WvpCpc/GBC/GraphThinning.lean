import WvpCpc.GBC.IncreasingSizes
import WvpCpc.GBC.ReverseGraphSystem
import WvpCpc.GBC.GraphSize
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC.ReverseGraphSystem
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (T : ReverseGraphSystem h)
noncomputable section

private theorem distinct_indices {i j K : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j)
    (ei : HomEquivalent r (T.obj i) K) (ej : HomEquivalent r (T.obj j) K) : i = j := by
  obtain ⟨⟨f,ff⟩,g,gg⟩ := ei
  obtain ⟨⟨u,uu⟩,v,vv⟩ := ej
  rcases h.ordinal_trichotomy oi oj with lt | eq | gt
  · exact (T.no_up i j oj lt _ (IsGraphHom.comp (h := h) (T.graph i oi) (T.graph j oj) ff vv)).elim
  · exact eq
  · exact (T.no_up j i oi gt _ (IsGraphHom.comp (h := h) (T.graph j oj) (T.graph i oi) uu gg)).elim

/-- Above a class bound for X, no vertex set of a stage injects into X. -/
theorem size_bound : ∃ b : M → M, h.ClassMap b ∧ ∀ X, OrdinalIn r (b X) ∧
    ∀ i, OrdinalIn r i → (r (b X) i ∨ b X = i) → ∀ f, ¬ Injection h (h.first (T.obj i)) X f := by
  obtain ⟨B,cB,spec⟩ := graph_indices_bound h T.obj_class (fun _ oi _ oj _ => T.distinct_indices oi oj)
  have cp : h.ClassMap (graphsOnSubsets h) :=
    h.classMap_product power_class ((h.classMap_product h.classMap_id h.classMap_id).comp h power_class)
  refine ⟨B ∘ graphsOnSubsets h,cp.comp h cB,fun X => ⟨(spec _).1,?_⟩⟩
  intro i oi bi f inj
  obtain ⟨K,ks,_,p,q,pf,qf,_⟩ := graph_on_subset h (T.graph i oi) inj
  have ib := (spec _).2 i oi K ks ⟨⟨p,pf⟩,q,qf⟩
  exact h.mem_irrefl i (((h.ordinal_subset (spec _).1 oi).2 bi) i ib)

/-- In the proof of Theorem 2.1, choose stages above X with strictly increasing vertex cardinalities. -/
theorem increasing_sizes (X : M) :
    ∃ t : M → M, h.ClassMap t ∧ (∀ a, OrdinalIn r a → OrdinalIn r (t a)) ∧
      (∀ a, OrdinalIn r a → r a (t a)) ∧
      (∀ a, OrdinalIn r a → ∀ i, r i a → r (t i) (t a)) ∧
      (∀ a, OrdinalIn r a → ∀ f, ¬ Injection h (h.first (T.obj (t a))) X f) ∧
      ∀ a, OrdinalIn r a → ∀ i, r i a → ∀ f, ¬ Injection h (h.first (T.obj (t a))) (h.first (T.obj (t i))) f := by
  obtain ⟨b,bc,large⟩ := T.size_bound
  exact ModelOps.increasing_sizes (T.obj_class.comp h h.classMap_first) bc large X

include T in
/-- Restrict the graph system to the subsequence with increasing vertex cardinalities. -/
theorem thin (X : M) : ∃ S : ReverseGraphSystem h,
    (∀ i, OrdinalIn r i → ∀ f, ¬ Injection h (h.first (S.obj i)) X f) ∧
    ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (S.obj j)) (h.first (S.obj i)) f := by
  obtain ⟨t,ct,ord,_,mono,large,inc⟩ := T.increasing_sizes X
  let arrow (p : M) := T.map (t (h.first p)) (t (h.second p))
  let S : ReverseGraphSystem h := {
    obj := T.obj ∘ t
    arrow := arrow
    obj_class := ct.comp h T.obj_class
    arrow_class := ((h.classMap_first.comp h ct).pair h (h.classMap_second.comp h ct)).comp h T.arrow_class
    graph := fun _ oi => T.graph _ (ord _ oi)
    hom := fun i j oj ij => by
      simpa only [arrow,h.first_pair,h.second_pair] using T.hom (t i) (t j) (ord _ oj) (ij.imp (mono _ oj _) (congrArg t))
    unique := fun _ _ oi oj => T.unique _ _ (ord _ oi) (ord _ oj)
    no_up := fun _ _ oj ij => T.no_up _ _ (ord _ oj) (mono _ oj _ ij) }
  exact ⟨S,large,inc⟩

end
end Cotorsion.GBC.ReverseGraphSystem
