import WvpCpc.GBC.GraphColimitToSmall
import WvpCpc.GBC.WilsonRepresentatives

namespace Cotorsion.GBC.InternalModule.Linear
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable {X Y Z : Fields M} {f k : M}
noncomputable section

theorem factor_of_range (mX : RightModule h R X) (mY : RightModule h R Y) (lf : Linear h (R 0) X Z f)
    (lk : Linear h (R 0) Y Z k) (mono : Injection h (Y 0) (Z 0) k)
    (image : ∀ x, r x (X 0) → ∃ y, r y (Y 0) ∧ h.value k y=h.value f x) :
    ∃! l, Linear h (R 0) X Y l ∧ h.compose l k=f := by
  obtain ⟨back,cb,ev⟩ := ModelOps.partial_inverse h ((h.classMap_const k).apply h h.classMap_id) (Y 0)
  have ct := ((h.classMap_const f).apply h h.classMap_id).comp h cb
  obtain ⟨_,l,fl,val,_⟩ := ct.onSet h (X 0)
  have e (x : M) (mx : r x (X 0)) : r (h.value l x) (Y 0) ∧ h.value k (h.value l x)=h.value f x := by
    rw [val x mx]
    exact ev _ (image x mx)
  have L : Linear h (R 0) X Y l := by
    refine ⟨h.IsFunction_of_values fl (fun x mx => (e x mx).1),?_,?_⟩
    · intro x mx y my
      have m := h.bin_mem mX.add_func mx my
      apply mono.inj _ (e _ m).1 _ (h.bin_mem mY.add_func (e _ mx).1 (e _ my).1)
      rw [(e _ m).2,lf.map_add _ mx _ my,lk.map_add _ (e _ mx).1 _ (e _ my).1,(e _ mx).2,(e _ my).2]
    · intro a ma x mx
      have m := h.bin_mem mX.smul_func ma mx
      apply mono.inj _ (e _ m).1 _ (h.bin_mem mY.smul_func ma (e _ mx).1)
      rw [(e _ m).2,lf.map_smul _ ma _ mx,lk.map_smul _ ma _ (e _ mx).1,(e _ mx).2]
  refine ⟨l,⟨L,h.function_ext (h.compose_function L.func lk.func) lf.func (fun x mx => (h.compose_value L.func mx).trans (e x mx).2)⟩,?_⟩
  rintro p ⟨lin,ep⟩
  exact h.function_ext lin.func L.func (fun x mx => mono.inj _ (h.value_mem lin.func mx) _ (e x mx).1
    ((h.compose_value lin.func mx).symm.trans ((congrArg (fun t => h.value t x) ep).trans (e x mx).2.symm)))

end
end Cotorsion.GBC.InternalModule.Linear

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

theorem completeGraph_mem_objects (I : M) : r (completeGraph h I) (objects h I) :=
  (mem_objects h).2 ⟨h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 (fun _ m => m),(h.mem_powerSet _ _).2 (fun _ m => m)⟩,isGraph_completeGraph h I⟩

/-- A map to the complete graph on I which is injective on a prescribed small subgraph. -/
theorem separates_stage {Y I W : M} (gy : IsGraph r Y) (ne : ∃ x, r x I) (hw : r W (smallSubsets h Y I)) :
    ∃ f, IsGraphHom r Y (completeGraph h I) f ∧
      ∀ x, r x W → ∀ y, r y W → h.value f x=h.value f y → x=y := by
  obtain ⟨sub,j,inj⟩ := (mem_smallSubsets h).1 hw
  obtain ⟨d,md⟩ := ne
  let val (x : M) := if r x W then h.value j x else d
  have cv : h.ClassMap val := Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const W))
    ((h.classMap_const j).apply h h.classMap_id) (h.classMap_const d)
  obtain ⟨_,f,ff,ev,_⟩ := cv.onSet h (h.first Y)
  have fi : IsFunction r (h.first Y) I f := h.IsFunction_of_values ff (fun x mx => by
    rw [ev x mx]
    by_cases m : r x W
    · simpa only [val,if_pos m] using h.value_mem inj.func m
    · simpa only [val,if_neg m] using md)
  have fg : IsFunction r (h.first Y) (h.first (completeGraph h I)) f := by simpa [completeGraph] using fi
  have g := IsGraphHom.of_values (h:=h) gy (isGraph_completeGraph h I) fg (fun x y _ mx my => by
    simpa only [completeGraph,h.second_pair,h.graphEntry_iff] using h.pair_mem_product.2 ⟨h.value_mem fi mx,h.value_mem fi my⟩)
  refine ⟨f,g,fun x mx y my e => inj.inj x mx y my ?_⟩
  simpa only [ev _ (sub _ mx),ev _ (sub _ my),val,if_pos mx,if_pos my] using e

end
end Cotorsion.GBC.BoundedGraph
