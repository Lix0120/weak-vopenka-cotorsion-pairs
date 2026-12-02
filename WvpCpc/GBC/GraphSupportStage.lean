import WvpCpc.GBC.GraphCountableSurjectivity
import WvpCpc.GBC.FreeModuleImage
import WvpCpc.GBC.SubgraphUnions

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {I S : M}
noncomputable section
open scoped Classical

theorem Charts.factor_hom {X Y f U : M} (D : Charts (h:=h) Y I S) (sub : SubsetOf r S (objects h I))
    (gx : IsGraph r X) (gf : IsGraphHom r X Y f) (hu : r U (smallSubsets h Y I)) (range : SubsetOf r (h.image f (h.first X)) U) :
    IsGraphHom r X (D.rep U) (D.factor U f) ∧ h.compose (D.factor U f) (D.inc U)=f := by
  have ff := (gf.values (h:=h)).1
  have inside (x : M) (mx : r x (h.first X)) := range _ (h.mem_image.2 ⟨x,mx,rfl⟩)
  have fu := h.IsFunction_of_values ff inside
  have fu' : IsFunction r (h.first X) (h.first (inducedGraph h Y U)) f := by simpa only [induced_vertices] using fu
  have gu := IsGraphHom.of_values (h:=h) gx (induced_graph h Y U) fu' (fun x y e mx my =>
    (induced_edge h).2 ⟨(gf.values (h:=h)).2 x y e mx my,inside x mx,inside y my⟩)
  have T := D.chart U hu
  have lf := h.compose_function fu T.back_func
  exact ⟨IsGraphHom.comp (h:=h) gx (D.rep_graph sub hu) gu T.back,
    h.function_ext (h.IsFunction_of_values (h.compose_function lf T.forward_func) (fun x mx =>
      (h.compose_value lf mx).symm ▸ ((mem_smallSubsets h).1 hu).1 _ (h.value_mem T.forward_func (h.value_mem lf mx)))) ff
        (fun x mx => (h.compose_value lf mx).trans ((congrArg (h.value (D.inc U)) (h.compose_value fu mx)).trans (T.right_value (inside x mx))))⟩

theorem word_image_bound (N : NaturalNumbers h) {X Y t p : M} (ip : Injection h (h.product N.set I) I p)
    (mx : r X (objects h I)) (mt : r t (N.words (graphHoms h X Y))) :
    ∃ U, r U (smallSubsets h Y I) ∧ ∀ f, r f (h.range t) → SubsetOf r (h.image f (h.first X)) U := by
  obtain ⟨n,mn,ft⟩ := N.mem_words.1 mt
  let a (i : M) := if r i n then h.image (h.value t i) (h.first X) else h.emptySet
  have ca : h.ClassMap a := Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const n))
    (h.classMap_image ((h.classMap_const t).apply h h.classMap_id) (h.classMap_const _)) (h.classMap_const _)
  have small (i : M) : r (a i) (smallSubsets h Y I) := by
    unfold a
    split_ifs with mi
    · exact image_small_of_hom ((mem_graphHoms h).1 (h.value_mem ft mi)) (ModuleFunctor.top_stage mx)
    · exact (mem_smallSubsets h).2 ⟨fun _ m => (h.not_mem_empty _ m).elim,h.identity h.emptySet,
        h.IsFunction_of_values (h.identity_function _) (fun _ m => (h.not_mem_empty _ m).elim),fun _ m => (h.not_mem_empty _ m).elim⟩
  obtain ⟨_,z,fz,ez,_⟩ := ca.onSet h N.set
  obtain ⟨U,mu,upper⟩ := smallSubsets_countably_directed N ip z (h.IsFunction_of_values fz (fun i mi => (ez i mi).symm ▸ small i))
  refine ⟨U,mu,?_⟩
  intro f mf
  obtain ⟨i,mi,rfl⟩ := (word_range ft).1 mf
  have ni := N.ordinal.1 _ mn _ mi
  have eq : h.value z i=h.image (h.value t i) (h.first X) := (ez i ni).trans (if_pos mi)
  exact eq ▸ upper i ni

theorem coefficient_stage (k : Coefficients h) {X Y p : M} (D : Charts (h:=h) Y I S) (sub : SubsetOf r S (objects h I))
    (ip : Injection h (h.product k.naturals.set I) I p) (mx : r X (objects h I)) (gy : IsGraph r Y)
    (v w : Vector k (graphHoms h X Y)) :
    ∃ U, r U (smallSubsets h Y I) ∧
      let Z := D.rep U
      let L := FreeModule.map k (graphHoms h X Z) (graphHoms h X Y) (postcompose h X Z (D.inc U))
      (∃ a, r a (coefficients k (graphHoms h X Z)) ∧ h.value L a=v.1) ∧
        ∃ b, r b (coefficients k (graphHoms h X Z)) ∧ h.value L b=w.1 := by
  let J := graphHoms h X Y
  obtain ⟨t,mt,ht⟩ := common_support k.naturals k.fields v.2 w.2
  obtain ⟨U,mu,hu⟩ := word_image_bound k.naturals ip mx mt
  have gx := ((mem_objects h).1 mx).2
  have gi := ((mem_graphInjections h).1 (D.inc_inj sub gy mu)).1
  have fp := postcompose_function h gx gy gi
  have lift (j : Point (r:=r) J) (mj : r j.1 (h.range t)) :
      ∃ i, r i (graphHoms h X (D.rep U)) ∧ h.value (postcompose h X (D.rep U) (D.inc U)) i=j.1 := by
    obtain ⟨gf,eq⟩ := D.factor_hom sub gx ((mem_graphHoms h).1 j.2) mu (hu _ mj)
    exact ⟨_,(mem_graphHoms h).2 gf,(postcompose_value h gf).trans eq⟩
  refine ⟨U,mu,lift_of_support_in_range k fp v (fun j nz => lift j (ht _ j.2 (Or.inl ?_))),
    lift_of_support_in_range k fp w (fun j nz => lift j (ht _ j.2 (Or.inr ?_)))⟩
  · exact fun e => nz (Subtype.ext e)
  · exact fun e => nz (Subtype.ext e)

end
end Cotorsion.GBC.BoundedGraph
