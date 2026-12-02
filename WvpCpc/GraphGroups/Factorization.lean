import WvpCpc.Tower.CountableGraphs
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u

namespace DirectedGraph
def vertexMap {X Y : DirectedGraph.{u}} (f : X ⟶ Y) : X.Vertex → Y.Vertex := (show X.graph.Adj →r Y.graph.Adj from f)

private def completeStage {Y : DirectedGraph.{u}} (i : Y.CountableSubsets) : DirectedGraph.{u} :=
  ⟨Option i.1,⟨fun _ _ => True⟩⟩

private noncomputable def toCompleteStage {Y : DirectedGraph.{u}} (i : Y.CountableSubsets) :
    Y ⟶ completeStage i := by
  classical
  exact ⟨fun x => if h : x ∈ i.1 then some ⟨x,h⟩ else none,fun _ => trivial⟩

private theorem injective_toCompleteStage {Y : DirectedGraph.{u}} (i : Y.CountableSubsets) :
    Function.Injective (vertexMap (Y.countableCocone.ι.app i ≫ toCompleteStage i)) := by
  classical
  intro x y h
  change (if hx : x.1 ∈ i.1 then some ⟨x.1,hx⟩ else (none : Option i.1)) =
    (if hy : y.1 ∈ i.1 then some ⟨y.1,hy⟩ else none) at h
  simpa only [dif_pos x.2,dif_pos y.2,Option.some.injEq] using h

end DirectedGraph

open DirectedGraph

private theorem map_comp_apply (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    {U V W : DirectedGraph.{u}} (a : U ⟶ V) (b : V ⟶ W) (x : F.obj U) :
    F.map b (F.map a x) = F.map (a ≫ b) x := by rw [F.map_comp]; rfl

/-- Przeździecki, Lemma 3.10 and Corollary 3.11. Each map from the group of a
countable graph factors through one countable subgraph of the target. -/
theorem factors_countable_of_lifts (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (joint : ∀ (Y : DirectedGraph.{u}) (y : F.obj Y), ∃ (i : Y.CountableSubsets)
      (v : F.obj (Y.countableDiagram.obj i)), F.map (Y.countableCocone.ι.app i) v = y)
    (inj : ∀ {U V : DirectedGraph.{u}} (f : U ⟶ V), Function.Injective (vertexMap f) →
      Function.Injective (F.map f))
    (X : DirectedGraph.{u}) (t : F.obj X)
    (lift : ∀ {U V : DirectedGraph.{u}}, Countable U.Vertex → Countable V.Vertex →
      ∀ (k : U ⟶ V), Function.Injective (vertexMap k) → ∀ (f : F.obj X ⟶ F.obj V),
      (∃ b : F.obj U, F.map k b = f t) → ∃ l : F.obj X ⟶ F.obj U, l ≫ F.map k = f)
    (Y : DirectedGraph.{u}) (h : F.obj X ⟶ F.obj Y) : ∃ (i : Y.CountableSubsets)
      (g : F.obj X ⟶ F.obj (Y.countableDiagram.obj i)), g ≫ F.map (Y.countableCocone.ι.app i) = h := by
  classical
  obtain ⟨i,b,hb⟩ := joint Y (h t)
  let f := F.map (Y.countableCocone.ι.app i)
  have hf : Function.Injective f := inj _ Subtype.val_injective
  have hr (x : F.obj X) : h x ∈ LinearMap.range f.hom := by
    obtain ⟨k,v,hv⟩ := joint Y (h x)
    let d := i ⊔ k
    let ik := Y.countableDiagram.map (homOfLE (show i ≤ d from le_sup_left))
    let kk := Y.countableDiagram.map (homOfLE (show k ≤ d from le_sup_right))
    let r := toCompleteStage d
    let j := Y.countableCocone.ι.app d ≫ r
    have hj : Function.Injective (vertexMap j) := injective_toCompleteStage d
    have hii : Function.Injective (vertexMap ik) := fun _ _ e => Subtype.ext (congrArg (fun z : d.1 => z.val) e)
    have hik : Function.Injective (vertexMap (ik ≫ j)) := hj.comp hii
    haveI : Countable d.1 := d.2.to_subtype
    have hd : Countable (completeStage d).Vertex := inferInstanceAs (Countable (Option d.1))
    have hi : ik ≫ j = Y.countableCocone.ι.app i ≫ r := by
      change ik ≫ Y.countableCocone.ι.app d ≫ r = _
      rw [← assoc,Y.countableCocone.w]
    obtain ⟨l,hl⟩ := lift i.2.to_subtype hd (ik ≫ j) hik (h ≫ F.map r)
      ⟨b,by rw [hi,F.map_comp,ModuleCat.comp_apply,hb]; rfl⟩
    have eq : F.map ik (l x) = F.map kk v := by
      apply inj j hj
      calc F.map j (F.map ik (l x)) = (h ≫ F.map r) x := by
             rw [← ModuleCat.comp_apply,← F.map_comp,← hl]; rfl
           _ = F.map r (F.map (Y.countableCocone.ι.app k) v) := by rw [hv]; rfl
           _ = F.map j (F.map kk v) := by
             have hk : kk ≫ j = Y.countableCocone.ι.app k ≫ r := by
               change kk ≫ Y.countableCocone.ι.app d ≫ r = _
               rw [← assoc,Y.countableCocone.w]
             exact (map_comp_apply F (Y.countableCocone.ι.app k) r v).trans
               (hk ▸ (map_comp_apply F kk j v).symm)
    refine ⟨l x,?_⟩
    calc f (l x) = F.map (Y.countableCocone.ι.app d) (F.map ik (l x)) := by
           rw [map_comp_apply F ik (Y.countableCocone.ι.app d),Y.countableCocone.w]
           rfl
         _ = F.map (Y.countableCocone.ι.app d) (F.map kk v) := congrArg _ eq
         _ = h x := by rw [map_comp_apply F kk (Y.countableCocone.ι.app d),Y.countableCocone.w]
                       exact hv
  let e := LinearEquiv.ofInjective f.hom hf
  let g := e.symm.toLinearMap.comp (h.hom.codRestrict (LinearMap.range f.hom) hr)
  exact ⟨i,ModuleCat.ofHom g,ModuleCat.hom_ext (LinearMap.ext (fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨h x,hr x⟩)))⟩

/-- The maps of the countable stages are jointly surjective. -/
theorem countableStages_jointly_surjective (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (Y : DirectedGraph.{u}) (hc : IsColimit (F.mapCocone Y.countableCocone))
    (y : F.obj Y) : ∃ (i : Y.CountableSubsets) (v : F.obj (Y.countableDiagram.obj i)),
      F.map (Y.countableCocone.ι.app i) v = y := by
  let H := Y.countableDiagram ⋙ F
  haveI : PreservesColimit H (forget (ModuleCat.{u} ℤᵐᵒᵖ)) :=
    preservesColimit_of_preserves_colimit_cocone (ModuleCat.FilteredColimits.colimitCoconeIsColimit H)
      (Types.TypeMax.colimitCoconeIsColimit (H ⋙ forget _))
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget _) hc) y

end Cotorsion
