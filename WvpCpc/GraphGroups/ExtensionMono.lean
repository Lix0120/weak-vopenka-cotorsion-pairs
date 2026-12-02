import WvpCpc.GraphGroups.Extension
import WvpCpc.GraphGroups.Factorization

namespace Cotorsion

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits DirectedGraph
universe u

/-- If a graph functor preserves colimits of countable induced subgraphs, preservation of
injections on countable graphs implies preservation of all graph injections. -/
theorem map_injective_of_countable (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (hc : ∀ X : DirectedGraph.{u}, IsColimit (F.mapCocone X.countableCocone))
    (hm : ∀ {U V : DirectedGraph.{u}}, Countable U.Vertex → Countable V.Vertex →
      ∀ g : U ⟶ V, Function.Injective (vertexMap g) → Function.Injective (F.map g))
    {X Y : DirectedGraph.{u}} (f : X ⟶ Y) (hf : Function.Injective (vertexMap f)) :
    Function.Injective (F.map f) := by
  classical
  intro x y h
  obtain ⟨i,v,hv⟩ := countableStages_jointly_surjective F X (hc X) (x-y)
  let k := X.countableCocone.ι.app i
  let Z : DirectedGraph.{u} := ⟨Option i.1,⟨fun _ _ => True⟩⟩
  let r : Y ⟶ Z := ⟨fun z => if h : ∃ a : i.1, vertexMap f a.val = z then some h.choose else none,fun _ => trivial⟩
  have hr (a : i.1) : vertexMap (k ≫ f ≫ r) a = some a := by
    have hex : ∃ b : i.1, vertexMap f b.val = vertexMap f a.val := ⟨a,rfl⟩
    exact (dif_pos hex).trans (congrArg some (Subtype.ext (hf hex.choose_spec)))
  have hinj : Function.Injective (vertexMap (k ≫ f ≫ r)) := fun a b he =>
    Option.some.inj ((hr a).symm.trans (he.trans (hr b)))
  letI : Countable i.1 := i.2.to_subtype
  have hinj' := hm i.2.to_subtype (inferInstanceAs (Countable (Option i.1))) (k ≫ f ≫ r) hinj
  have hzero : (F.map f) (x-y) = 0 := by rw [map_sub,h,sub_self]
  have hvzero : v = 0 := by
    apply hinj'
    rw [map_zero,Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply]
    change (F.map r) ((F.map f) ((F.map (X.countableCocone.ι.app i)) v)) = _
    rw [hv,hzero,map_zero]
  exact sub_eq_zero.mp (hv.symm.trans (hvzero ▸ map_zero _))

end Cotorsion
