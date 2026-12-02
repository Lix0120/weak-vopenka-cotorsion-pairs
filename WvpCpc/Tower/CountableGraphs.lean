import WvpCpc.Tower.Linearization
import Mathlib.Data.Set.Countable

namespace Cotorsion.DirectedGraph
open CategoryTheory CategoryTheory.Limits
universe u
variable (X : DirectedGraph.{u})

/-- The countable vertex sets of `X`, ordered by inclusion. -/
abbrev CountableSubsets := {s : Set X.Vertex // s.Countable}

instance : SemilatticeSup X.CountableSubsets :=
  Subtype.semilatticeSup fun _ _ hs ht => hs.union ht

instance : OrderBot X.CountableSubsets where
  bot := ⟨∅,Set.countable_empty⟩
  bot_le s := Set.empty_subset s.1

theorem countably_directed (g : ℕ → X.CountableSubsets) :
    ∃ i, ∀ n, g n ≤ i := by
  let s : X.CountableSubsets := ⟨⋃ n, (g n).1,Set.countable_iUnion fun n => (g n).2⟩
  exact ⟨s,fun n => Set.subset_iUnion (fun k => (g k).1) n⟩

def inducedSubgraph (s : Set X.Vertex) : DirectedGraph.{u} :=
  ⟨s,⟨fun x y => X.graph.Adj x.1 y.1⟩⟩

def countableDiagram : X.CountableSubsets ⥤ DirectedGraph.{u} where
  obj s := X.inducedSubgraph s.1
  map {s t} h := ⟨fun x => ⟨x.1,h.le x.2⟩,fun q => q⟩

def countableCocone : Cocone X.countableDiagram where
  pt := X
  ι := { app s := ⟨Subtype.val, fun h => h⟩ }

private def hom {G H : DirectedGraph.{u}} (f : G ⟶ H) : G.graph.Adj →r H.graph.Adj := f

private def singletonStage (x : X.Vertex) : X.CountableSubsets := ⟨{x},Set.countable_singleton _⟩

private def point (c : Cocone X.countableDiagram) (x : X.Vertex) : c.pt.Vertex :=
  hom (c.ι.app (singletonStage X x))
    ⟨x,Set.mem_singleton _⟩

private theorem app_eq_point (c : Cocone X.countableDiagram) (s : X.CountableSubsets) (x : s.1) :
    hom (c.ι.app s) x = point X c x.1 := by
  let h : singletonStage X x.1 ≤ s := Set.singleton_subset_iff.mpr x.2
  let z : (X.inducedSubgraph {x.1}).Vertex := ⟨x.1,Set.mem_singleton _⟩
  exact congrArg (fun f : X.countableDiagram.obj (singletonStage X x.1) ⟶ c.pt =>
    hom f z) (c.w (homOfLE h))

/-- A graph is the colimit of its induced countable subgraphs. -/
def countableCoconeIsColimit : IsColimit X.countableCocone where
  desc c := ⟨point X c, fun {x y} h => by
    let s : X.CountableSubsets := ⟨{x,y},(Set.countable_singleton y).insert x⟩
    let a : s.1 := ⟨x,Set.mem_insert _ _⟩
    let b : s.1 := ⟨y,Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    rw [← app_eq_point X c s a, ← app_eq_point X c s b]
    exact (hom (c.ι.app s)).map_rel (a := a) (b := b) h⟩
  fac c s := RelHom.ext fun x => (app_eq_point X c s x).symm
  uniq c f hf := by
    apply RelHom.ext
    intro x
    exact congrArg (fun k : X.countableDiagram.obj (singletonStage X x) ⟶ c.pt =>
      hom k (⟨x,Set.mem_singleton _⟩ : (X.inducedSubgraph {x}).Vertex))
      (hf (singletonStage X x))

private def post {V Y Z : DirectedGraph.{u}} (g : Y ⟶ Z) :
    FreeAbelianGroup (V ⟶ Y) →+ FreeAbelianGroup (V ⟶ Z) :=
  FreeAbelianGroup.map (fun f => f ≫ g)

private theorem post_comp {V A B Y : DirectedGraph.{u}} (g : A ⟶ B) (h : B ⟶ Y)
    (x : FreeAbelianGroup (V ⟶ A)) : post h (post g x) = post (g ≫ h) x := by
  unfold post
  rw [← FreeAbelianGroup.map_comp_apply]
  rfl

/-- Each finite linear combination of maps from a countable graph has a countable target. -/
private theorem exists_post [Countable X.Vertex] (Y : DirectedGraph.{u})
    (z : FreeAbelianGroup (X ⟶ Y)) :
    ∃ (i : Y.CountableSubsets) (v : FreeAbelianGroup (X ⟶ Y.countableDiagram.obj i)),
      post (Y.countableCocone.ι.app i) v = z := by
  induction z using FreeAbelianGroup.induction_on with
  | C0 => exact ⟨⊥,0,map_zero _⟩
  | C1 f =>
    let i : Y.CountableSubsets := ⟨Set.range (hom f),Set.countable_range _⟩
    let g : X ⟶ Y.countableDiagram.obj i :=
      ⟨fun x => ⟨hom f x,Set.mem_range_self x⟩,fun h => (hom f).map_rel h⟩
    exact ⟨i,FreeAbelianGroup.of g,rfl⟩
  | Cn f ih =>
    obtain ⟨i,v,hv⟩ := ih
    exact ⟨i,-v, by rw [map_neg,hv]⟩
  | Cp x y hx hy =>
    obtain ⟨i,v,rfl⟩ := hx
    obtain ⟨j,w,rfl⟩ := hy
    let k := i ⊔ j
    let a := Y.countableDiagram.map (homOfLE (show i ≤ k from le_sup_left))
    let b := Y.countableDiagram.map (homOfLE (show j ≤ k from le_sup_right))
    exact ⟨k,post a v + post b w,by rw [map_add,post_comp,post_comp]; rfl⟩

end Cotorsion.DirectedGraph

namespace Cotorsion
open CategoryTheory CategoryTheory.Limits
universe u

/-- For the graph-to-group realization, countable source graphs suffice if the
functor preserves the defining colimits of countable subgraphs. -/
theorem almostFull_of_countable (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (hf : ∀ X : DirectedGraph.{u}, IsColimit (F.mapCocone X.countableCocone))
    (h : ∀ (X Y : DirectedGraph.{u}), Countable X.Vertex → Function.Bijective (linearize F X Y)) :
    AlmostFull F := by
  intro X Y
  apply linearize_colimit_bijective F X.countably_directed X.countableCocone
    X.countableCoconeIsColimit (hf X) Y
  exact fun i => h _ Y i.2.to_subtype

/-- The countable-pair reduction in Przeździecki, Remark 3.12 and Theorem 3.14. -/
theorem almostFull_of_countable_pairs (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (hc : ∀ X : DirectedGraph.{u}, IsColimit (F.mapCocone X.countableCocone))
    (hm : ∀ (Y : DirectedGraph.{u}) (i : Y.CountableSubsets), Mono (F.map (Y.countableCocone.ι.app i)))
    (hf : ∀ (X Y : DirectedGraph.{u}), Countable X.Vertex → ∀ f : F.obj X ⟶ F.obj Y,
      ∃ (i : Y.CountableSubsets) (g : F.obj X ⟶ F.obj (Y.countableDiagram.obj i)),
        g ≫ F.map (Y.countableCocone.ι.app i) = f)
    (hγ : ∀ (X Y : DirectedGraph.{u}), Countable X.Vertex → Countable Y.Vertex →
      Function.Bijective (linearize F X Y)) : AlmostFull F := by
  apply almostFull_of_countable F hc
  intro X Y hX
  letI := hX
  have natural (i : Y.CountableSubsets) (z : FreeAbelianGroup (X ⟶ Y.countableDiagram.obj i)) :
      linearize F X Y (DirectedGraph.post (Y.countableCocone.ι.app i) z) =
        linearize F X _ z ≫ F.map (Y.countableCocone.ι.app i) := by
    have eq : (linearize F X Y).comp (DirectedGraph.post (Y.countableCocone.ι.app i)) =
        (Preadditive.rightComp _ (F.map (Y.countableCocone.ι.app i))).comp (linearize F X _) := by
      apply FreeAbelianGroup.lift.ext
      intro f
      change FreeAbelianGroup.lift F.map (FreeAbelianGroup.map _ (FreeAbelianGroup.of f)) =
        FreeAbelianGroup.lift F.map (FreeAbelianGroup.of f) ≫ _
      rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift.of, FreeAbelianGroup.lift.of, F.map_comp]
    exact DFunLike.congr_fun eq z
  constructor
  · intro x y h
    obtain ⟨i,v,hv⟩ := X.exists_post Y (x-y)
    haveI := hm Y i
    have hz : linearize F X _ v = 0 := by
      apply (cancel_mono (F.map (Y.countableCocone.ι.app i))).mp
      rw [← natural, hv, map_sub, h, sub_self, zero_comp]
    have hv₀ := (hγ _ _ hX i.2.to_subtype).injective (hz.trans (map_zero _).symm)
    exact sub_eq_zero.mp (hv.symm.trans (hv₀ ▸ map_zero _))
  · intro f
    obtain ⟨i,g,rfl⟩ := hf X Y hX f
    obtain ⟨v,rfl⟩ := (hγ _ _ hX i.2.to_subtype).surjective g
    exact ⟨_,natural i v⟩

end Cotorsion
