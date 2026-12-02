import WvpCpc.OneRing.Evaluation
import WvpCpc.OneRing.Cardinality
import WvpCpc.Precover.FiberCoordinates

namespace Cotorsion.OneRing
open CategoryTheory Set Classical
universe u
variable {κ : Cardinal.{u}}
variable {G : DirectedGraph.{u}} {L K : ModuleCat.{u} (R κ)ᵐᵒᵖ}
variable (q : L ⟶ M κ G)

noncomputable def fibers : InverseSets (SmallSets κ G.Vertex) where
  obj s := {v : corner L (Stage.rep G s) // q v.val = inclusionVector G s}
  res {s t} h v := ⟨cornerPull L (Stage.transition G h) v.val,by
    change q (arr _ • v.val.val) = _
    rw [q.hom.map_smul,v.prop,inclusion_restrict]⟩
  res_self _ v := Subtype.ext (by dsimp; rw [Stage.transition_self,cornerPull_self])
  res_comp h g v := Subtype.ext (by dsimp; rw [cornerPull_comp,Stage.transition_comp])

theorem fibers_nonempty (hs : Function.Surjective q) (s : SmallSets κ G.Vertex) : Nonempty ((fibers q).obj s) := by
  obtain ⟨z,hz⟩ := hs (inclusionVector G s)
  let e := arr (𝟙 (Stage.rep G s))
  refine ⟨⟨⟨e • z,?_⟩,?_⟩⟩
  · change e • (e • z) = e • z
    rw [← mul_smul]
    simp [e,arr_mul]
  · change q (e • z) = _
    rw [q.hom.map_smul,hz]
    exact inclusion_fixed G s

variable {q} (J : K ⟶ L) {w : J ≫ q = 0} (hE : (ShortComplex.mk J q w).ShortExact)

include hE in
private theorem difference_exists {s : SmallSets κ G.Vertex} (x y : (fibers q).obj s) :
    ∃ v : corner K (Stage.rep G s), J v.val = x.val.val - y.val.val := by
  have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker (ShortComplex.mk J q w)).mp hE.exact
  have h : x.val.val - y.val.val ∈ LinearMap.ker q.hom := by change q _ = 0; rw [map_sub,x.prop,y.prop,sub_self]
  change LinearMap.range J.hom = LinearMap.ker q.hom at hr
  rw [← hr] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨v,?_⟩,hv⟩
  apply hE.moduleCat_injective_f
  change J (arr _ • v) = J v
  rw [J.hom.map_smul,hv,smul_sub,x.val.prop,y.val.prop]

noncomputable def difference {s : SmallSets κ G.Vertex} (x y : (fibers q).obj s) : corner K (Stage.rep G s) :=
  (difference_exists J hE x y).choose

theorem map_difference {s : SmallSets κ G.Vertex} (x y : (fibers q).obj s) :
    J (difference J hE x y).val = x.val.val - y.val.val := (difference_exists J hE x y).choose_spec

theorem difference_sub {s : SmallSets κ G.Vertex} (x y o : (fibers q).obj s) :
    difference J hE x o - difference J hE y o = difference J hE x y := by
  apply Subtype.ext
  apply hE.moduleCat_injective_f
  change J (_ - _) = J _
  rw [map_sub,map_difference,map_difference,map_difference]
  abel

theorem difference_res {s t : SmallSets κ G.Vertex} (h : s ≤ t) (x y : (fibers q).obj t) :
    difference J hE ((fibers q).res h x) ((fibers q).res h y) =
      cornerPull K (Stage.transition G h) (difference J hE x y) := by
  apply Subtype.ext
  apply hE.moduleCat_injective_f
  change J _ = J (arr _ • _)
  rw [map_difference,J.hom.map_smul,map_difference,smul_sub]
  rfl

noncomputable def fiberEquiv {s : SmallSets κ G.Vertex} (o : (fibers q).obj s) :
    (fibers q).obj s ≃ corner K (Stage.rep G s) where
  toFun x := difference J hE x o
  invFun v := ⟨⟨J v.val + o.val.val,by
    change arr (𝟙 _) • (J v.val + o.val.val) = _
    rw [smul_add,← J.hom.map_smul,v.prop,o.val.prop]⟩,by
    change q (J v.val + o.val.val) = _
    rw [map_add,show q (J v.val) = 0 from DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp w) _,zero_add,o.prop]⟩
  left_inv v := Subtype.ext (Subtype.ext (by change J (difference J hE v o).val + o.val.val = _; rw [map_difference,sub_add_cancel]))
  right_inv v := Subtype.ext (hE.moduleCat_injective_f (by
    change J (difference J hE _ _).val = J v.val
    rw [map_difference]
    exact add_sub_cancel_right _ _))

variable [Fact (Cardinal.aleph0 ≤ κ)]

noncomputable def sectionOfFiber (z : (fibers q).Sections) : M κ G ⟶ L :=
  ModuleCat.ofHom (fromSection (κ := κ) (G := G) (X := L)
    ⟨fun s => (z.val s).val,fun s t h => congrArg Subtype.val (z.prop s t h)⟩)

theorem sectionOfFiber_comp (z : (fibers q).Sections) : sectionOfFiber z ≫ q = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply hom_ext_inclusion
  intro s
  change q (fromSection _ (inclusionVector G s)) = inclusionVector G s
  rw [fromSection_inclusion]
  exact (z.val s).prop

end Cotorsion.OneRing
