import WvpCpc.Tower.FreeAbelianLimit
import WvpCpc.Tower.Graph
import Mathlib.GroupTheory.FreeAbelianGroupFinsupp
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Yoneda

namespace Cotorsion.FreeAbelianLimit
open CategoryTheory Opposite FreeAbelianGroup
universe u v u' v'

private theorem toFinsupp_map {A B : Type*} (f : A → B) (x : FreeAbelianGroup A) :
    toFinsupp (map f x) = (toFinsupp x).mapDomain f := by
  have eq : toFinsupp.comp (map f) = (Finsupp.mapDomain.addMonoidHom f).comp toFinsupp := by
    apply lift.ext
    intro a
    simp [Finsupp.mapDomain_single]
  exact DFunLike.congr_fun eq x

variable {I : Type u} [SemilatticeSup I] [OrderBot I] (F : Iᵒᵖ ⥤ Type v)

theorem map_evaluation_injective :
    Function.Injective (fun z : FreeAbelianGroup F.sections => fun i => map (evaluation F i) z) := by
  intro x y h
  apply (equivFinsupp _).injective
  apply mapDomain_evaluation_injective F
  funext i
  exact (toFinsupp_map _ _).symm.trans ((congrArg toFinsupp (congrFun h i)).trans (toFinsupp_map _ _))

/-- Free abelian groups commute with limits over countably codirected semilattices. -/
theorem existsUnique_map_evaluation (hω : ∀ g : ℕ → I, ∃ i, ∀ n, g n ≤ i)
    (z : (i : I) → FreeAbelianGroup (F.obj (op i)))
    (hz : ∀ {i j : I} (h : i ≤ j), map (restriction F h) (z j) = z i) :
    ∃! x : FreeAbelianGroup F.sections, ∀ i, map (evaluation F i) x = z i := by
  have h' {i j : I} (h : i ≤ j) : (toFinsupp (z j)).mapDomain (restriction F h) = toFinsupp (z i) :=
    (toFinsupp_map _ _).symm.trans (congrArg toFinsupp (hz h))
  obtain ⟨v,hv,_⟩ := existsUnique_mapDomain_evaluation F (fun i => toFinsupp (z i)) h' hω
  let x := (equivFinsupp _).symm v
  have hx (i : I) : map (evaluation F i) x = z i := by
    apply (equivFinsupp _).injective
    change toFinsupp (map _ _) = toFinsupp _
    rw [toFinsupp_map, show toFinsupp x = v from (equivFinsupp _).apply_symm_apply _, hv]
  exact ⟨x,hx,fun y hy => map_evaluation_injective F (funext fun i => (hy i).trans (hx i).symm)⟩

end Cotorsion.FreeAbelianLimit

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

universe i c d v w
variable {I : Type i} [SemilatticeSup I] [OrderBot I] {C : Type c} [Category.{v} C]
  {D : Type d} [Category.{w} D] [Preadditive D]
variable (L : C ⥤ D)

abbrev linearize (X Y : C) : FreeAbelianGroup (X ⟶ Y) →+ (L.obj X ⟶ L.obj Y) :=
  FreeAbelianGroup.lift L.map

private theorem linearize_precomp {X X' Y : C} (f : X ⟶ X') (x : FreeAbelianGroup (X' ⟶ Y)) :
    linearize L X Y (FreeAbelianGroup.map (fun g => f ≫ g) x) = L.map f ≫ linearize L X' Y x := by
  have e : (linearize L X Y).comp (FreeAbelianGroup.map (fun g => f ≫ g)) =
      (Preadditive.leftComp _ (L.map f)).comp (linearize L X' Y) := by
    apply FreeAbelianGroup.lift.ext
    intro g
    simp [linearize, Preadditive.leftComp]
  exact DFunLike.congr_fun e x

private def homSections {H : I ⥤ C} {c : Cocone H} (hc : IsColimit c) (Y : C) :
    (c.pt ⟶ Y) ≃ (H.op ⋙ yoneda.obj Y).sections where
  toFun f := ⟨fun i => c.ι.app i.unop ≫ f, fun h => by
    exact (reassoc_of% c.w h.unop) f⟩
  invFun t := hc.desc ⟨Y, { app i := t.1 (op i)
                            naturality := fun i j h => (t.2 h.op).trans (comp_id _).symm }⟩
  left_inv f := hc.hom_ext (fun i => hc.fac _ i)
  right_inv t := Subtype.ext (funext fun i => hc.fac _ i.unop)

private theorem map_equiv_symm {A B : Type*} (e : A ≃ B) (x : FreeAbelianGroup A) :
    FreeAbelianGroup.map e.symm (FreeAbelianGroup.map e x) = x := by
  rw [← FreeAbelianGroup.map_comp_apply, show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,
    FreeAbelianGroup.map_id_apply]

/-- If the canonical map on hom groups is bijective at each stage of a countably
directed diagram and `L` preserves its colimit, it is bijective at the colimit. -/
theorem linearize_colimit_bijective (hω : ∀ g : ℕ → I, ∃ i, ∀ n, g n ≤ i)
    {H : I ⥤ C} (c : Cocone H) (hc : IsColimit c) (hLc : IsColimit (L.mapCocone c))
    (Y : C) (hi : ∀ i, Function.Bijective (linearize L (H.obj i) Y)) :
    Function.Bijective (linearize L c.pt Y) := by
  let S := H.op ⋙ yoneda.obj Y
  let e := homSections hc Y
  have reindex (i : I) (x : FreeAbelianGroup (c.pt ⟶ Y)) :
      FreeAbelianGroup.map (FreeAbelianLimit.evaluation S i) (FreeAbelianGroup.map e x) =
        FreeAbelianGroup.map (fun g => c.ι.app i ≫ g) x := by
    rw [← FreeAbelianGroup.map_comp_apply]
    rfl
  constructor
  · intro x x' h
    have he : FreeAbelianGroup.map e x = FreeAbelianGroup.map e x' := by
      apply FreeAbelianLimit.map_evaluation_injective S
      funext i
      dsimp only
      rw [reindex i x, reindex i x']
      apply (hi i).injective
      rw [linearize_precomp, linearize_precomp]
      exact congrArg (fun f => L.map (c.ι.app i) ≫ f) h
    exact (map_equiv_symm e x).symm.trans ((congrArg (FreeAbelianGroup.map e.symm) he).trans
      (map_equiv_symm e x'))
  · intro f
    let e' (i : I) := Equiv.ofBijective (linearize L (H.obj i) Y) (hi i)
    let z (i : I) := (e' i).symm (L.map (c.ι.app i) ≫ f)
    have hz (i : I) : linearize L _ _ (z i) = L.map (c.ι.app i) ≫ f := (e' i).apply_symm_apply _
    have compat {i j : I} (hij : i ≤ j) :
        FreeAbelianGroup.map (FreeAbelianLimit.restriction S hij) (z j) = z i := by
      apply (hi i).injective
      change linearize L _ _ (FreeAbelianGroup.map (fun g => H.map (homOfLE hij) ≫ g) _) = _
      rw [linearize_precomp, hz, hz, ← assoc, ← L.map_comp, c.w]
    obtain ⟨t,ht,_⟩ := FreeAbelianLimit.existsUnique_map_evaluation S hω z compat
    let x := FreeAbelianGroup.map e.symm t
    have hxt : FreeAbelianGroup.map e x = t := map_equiv_symm e.symm t
    refine ⟨x,hLc.hom_ext fun i => ?_⟩
    change L.map (c.ι.app i) ≫ linearize L c.pt Y x = L.map (c.ι.app i) ≫ f
    erw [← linearize_precomp L (c.ι.app i) x, ← reindex i x, hxt, ht, hz]

end Cotorsion
