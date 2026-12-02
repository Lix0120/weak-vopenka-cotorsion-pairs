import WvpCpc.GraphGroups.CountableFunctor
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

namespace Cotorsion.CountableGraph

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u
variable (F : CountableGraph ⥤ ModuleCat.{u} ℤᵐᵒᵖ)

/-- The extension of a functor on coded countable graphs to all directed graphs. -/
noncomputable def extension : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ :=
  inclusion.pointwiseLeftKanExtension F

noncomputable def extensionUnit : F ⟶ inclusion ⋙ extension F := inclusion.pointwiseLeftKanExtensionUnit F

private noncomputable def pointwise (X : DirectedGraph.{u}) :
    (Functor.LeftExtension.mk _ (extensionUnit F)).IsPointwiseLeftKanExtensionAt X :=
  inclusion.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F X

/-- The extension agrees naturally with the original functor on countable graph codes. -/
noncomputable def extensionIso : F ≅ inclusion ⋙ extension F := by
  letI : IsIso (extensionUnit F) := (inclusion.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isIso_hom
  exact asIso (extensionUnit F)

private def hom {X Y : DirectedGraph.{u}} (f : X ⟶ Y) : X.graph.Adj →r Y.graph.Adj := f

private def imageStage {U : CountableGraph} {X : DirectedGraph.{u}} (f : inclusion.obj U ⟶ X) : X.CountableSubsets :=
  ⟨Set.range (hom f),by
    letI : Countable (inclusion.obj U).Vertex := inferInstanceAs (Countable (ULift.{u} U.vertices))
    exact Set.countable_range _⟩

private def factor {U : CountableGraph} {X : DirectedGraph.{u}} (f : inclusion.obj U ⟶ X)
    {i : X.CountableSubsets} (hi : imageStage f ≤ i) : inclusion.obj U ⟶ X.countableDiagram.obj i :=
  ⟨fun x => ⟨hom f x,hi ⟨x,rfl⟩⟩,fun h => (hom f).map_rel h⟩

private theorem factor_comp {U : CountableGraph} {X : DirectedGraph.{u}} (f : inclusion.obj U ⟶ X)
    {i : X.CountableSubsets} (hi : imageStage f ≤ i) :
    factor f hi ≫ X.countableCocone.ι.app i = f := RelHom.ext fun _ => rfl

private noncomputable def leg {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F))
    {U : CountableGraph} (f : inclusion.obj U ⟶ X) : F.obj U ⟶ c.pt :=
  (extensionUnit F).app U ≫ (extension F).map (factor f le_rfl) ≫ c.ι.app (imageStage f)

private theorem leg_eq {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F))
    {U : CountableGraph} (f : inclusion.obj U ⟶ X) {i : X.CountableSubsets} (hi : imageStage f ≤ i) :
    leg F c f = (extensionUnit F).app U ≫ (extension F).map (factor f hi) ≫ c.ι.app i := by
  have h : factor f le_rfl ≫ X.countableDiagram.map (homOfLE hi) = factor f hi := RelHom.ext fun _ => rfl
  have hc := c.w (homOfLE hi)
  change (extension F).map (X.countableDiagram.map (homOfLE hi)) ≫ c.ι.app i = c.ι.app (imageStage f) at hc
  rw [leg,← hc,← assoc ((extension F).map _) _ _,← Functor.map_comp,h]

private theorem leg_factor {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F))
    {U : CountableGraph} {i : X.CountableSubsets} (g : inclusion.obj U ⟶ X.countableDiagram.obj i) :
    leg F c (g ≫ X.countableCocone.ι.app i) = (extensionUnit F).app U ≫ (extension F).map g ≫ c.ι.app i := by
  let hi : imageStage (g ≫ X.countableCocone.ι.app i) ≤ i := by
    rintro _ ⟨x,rfl⟩
    exact (hom g x).prop
  have h : factor (g ≫ X.countableCocone.ι.app i) hi = g := RelHom.ext fun _ => rfl
  rw [leg_eq F c _ hi,h]

private noncomputable def extendCocone {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F)) :
    Cocone (CostructuredArrow.proj inclusion X ⋙ F) where
  pt := c.pt
  ι := {
    app := fun P => leg F c P.hom
    naturality := by
      intro P Q h
      dsimp only [Functor.comp_map,CostructuredArrow.proj_map,Functor.const_obj_map,comp_id]
      let j := imageStage Q.hom
      let t := factor Q.hom le_rfl
      have h₁ : inclusion.map h.left ≫ t ≫ X.countableCocone.ι.app j = P.hom := by
        exact (congrArg (inclusion.map h.left ≫ ·) (factor_comp Q.hom le_rfl)).trans (CostructuredArrow.w h)
      have h₂ := leg_factor F c (inclusion.map h.left ≫ t)
      rw [assoc,h₁] at h₂
      rw [h₂,leg]
      rw [Functor.map_comp,assoc]
      exact (extensionUnit F).naturality_assoc h.left _ }

private noncomputable def descend {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F)) :
    (extension F).obj X ⟶ c.pt := (pointwise F X).desc (extendCocone F c)

private theorem descend_fac {X : DirectedGraph.{u}} (c : Cocone (X.countableDiagram ⋙ extension F))
    {U : CountableGraph} (f : inclusion.obj U ⟶ X) :
    (extensionUnit F).app U ≫ (extension F).map f ≫ descend F c = leg F c f := by
  exact (assoc _ _ _).symm.trans ((pointwise F X).fac (extendCocone F c) (CostructuredArrow.mk f))

/-- At every graph X the extension is the colimit over the countable induced subgraphs of X. -/
noncomputable def extensionIsColimit (X : DirectedGraph.{u}) : IsColimit ((extension F).mapCocone X.countableCocone) where
  desc := descend F
  fac c i := by
    apply (pointwise F (X.countableDiagram.obj i)).hom_ext
    intro P
    change ((extensionUnit F).app P.left ≫ (extension F).map P.hom) ≫
      (extension F).map (X.countableCocone.ι.app i) ≫ descend F c = _ 
    rw [assoc,← assoc ((extension F).map _) _ _,← Functor.map_comp,descend_fac]
    exact (leg_factor (X := X) F c (i := i) P.hom).trans (assoc _ _ _).symm
  uniq c f hf := by
    apply (pointwise F X).hom_ext
    intro P
    change ((extensionUnit F).app P.left ≫ (extension F).map P.hom) ≫ f =
      ((extensionUnit F).app P.left ≫ (extension F).map P.hom) ≫ descend F c
    have fac := factor_comp (X := X) P.hom le_rfl
    have f' := hf (imageStage P.hom)
    change (extension F).map (X.countableCocone.ι.app (imageStage P.hom)) ≫ f = c.ι.app _ at f'
    rw [assoc,assoc,descend_fac]
    conv_lhs => rw [← fac,Functor.map_comp,assoc, f']
    rfl

end Cotorsion.CountableGraph
