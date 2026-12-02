import WvpCpc.Generic.Presentation
import WvpCpc.Generic.Modules
import WvpCpc.Precover.FiberCoordinates

namespace Cotorsion.Generic.Presentation
open CategoryTheory Opposite Set Classical OneRing
universe u
variable {C D : Type u} [SmallCategory C] [SemilatticeSup D] {P : Cᵒᵖ ⥤ Type u}
variable (F : Presentation P D) {L K : ModuleCat.{u} (algebra C)ᵐᵒᵖ}
variable (q : L ⟶ ModuleOf P)

noncomputable def fibers : InverseSets (D) where
  obj s := {v : corner L (F.rep s) // q v.val = F.inclusion s}
  res {s t} h v := ⟨cornerPull L (F.transition h) v.val,by
    change q (arr _ • v.val.val) = _
    rw [q.hom.map_smul,v.prop,F.restrict_inclusion]⟩
  res_self _ v := Subtype.ext (by dsimp; rw [F.trans_id,cornerPull_self])
  res_comp h g v := Subtype.ext (by dsimp; rw [cornerPull_comp,F.trans_comp])

theorem fibers_nonempty (hs : Function.Surjective q) (s : D) : Nonempty ((F.fibers q).obj s) := by
  obtain ⟨z,hz⟩ := hs (F.inclusion s)
  let e := arr (𝟙 (F.rep s))
  refine ⟨⟨⟨e • z,?_⟩,?_⟩⟩
  · change e • (e • z) = e • z
    rw [← mul_smul]
    simp [e,arr_mul]
  · change q (e • z) = _
    rw [q.hom.map_smul,hz]
    exact F.fixed_inclusion s

variable {q} (J : K ⟶ L) {w : J ≫ q = 0} (hE : (ShortComplex.mk J q w).ShortExact)

include hE in
private theorem difference_exists {s : D} (x y : (F.fibers q).obj s) :
    ∃ v : corner K (F.rep s), J v.val = x.val.val - y.val.val := by
  have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker (ShortComplex.mk J q w)).mp hE.exact
  have h : x.val.val - y.val.val ∈ LinearMap.ker q.hom := by change q _ = 0; rw [map_sub,x.prop,y.prop,sub_self]
  change LinearMap.range J.hom = LinearMap.ker q.hom at hr
  rw [← hr] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨v,?_⟩,hv⟩
  apply hE.moduleCat_injective_f
  change J (arr _ • v) = J v
  rw [J.hom.map_smul,hv,smul_sub,x.val.prop,y.val.prop]

noncomputable def difference {s : D} (x y : (F.fibers q).obj s) : corner K (F.rep s) :=
  (F.difference_exists J hE x y).choose

theorem map_difference {s : D} (x y : (F.fibers q).obj s) :
    J (F.difference J hE x y).val = x.val.val - y.val.val := (F.difference_exists J hE x y).choose_spec

theorem difference_sub {s : D} (x y o : (F.fibers q).obj s) :
    F.difference J hE x o - F.difference J hE y o = F.difference J hE x y := by
  apply Subtype.ext
  apply hE.moduleCat_injective_f
  change J (_ - _) = J _
  rw [map_sub,map_difference,map_difference,map_difference]
  abel

theorem difference_res {s t : D} (h : s ≤ t) (x y : (F.fibers q).obj t) :
    F.difference J hE ((F.fibers q).res h x) ((F.fibers q).res h y) =
      cornerPull K (F.transition h) (F.difference J hE x y) := by
  apply Subtype.ext
  apply hE.moduleCat_injective_f
  change J _ = J (arr _ • _)
  rw [map_difference,J.hom.map_smul,map_difference,smul_sub]
  rfl

noncomputable def fiberEquiv {s : D} (o : (F.fibers q).obj s) :
    (F.fibers q).obj s ≃ corner K (F.rep s) where
  toFun x := F.difference J hE x o
  invFun v := ⟨⟨J v.val + o.val.val,by
    change arr (𝟙 _) • (J v.val + o.val.val) = _
    rw [smul_add,← J.hom.map_smul,v.prop,o.val.prop]⟩,by
    change q (J v.val + o.val.val) = _
    rw [map_add,show q (J v.val) = 0 from DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp w) _,zero_add,o.prop]⟩
  left_inv v := Subtype.ext (Subtype.ext (by change J (F.difference J hE v o).val + o.val.val = _; rw [map_difference,sub_add_cancel]))
  right_inv v := Subtype.ext (hE.moduleCat_injective_f (by
    change J (F.difference J hE _ _).val = J v.val
    rw [map_difference]
    exact add_sub_cancel_right _ _))



noncomputable def sectionOfFiber (z : (F.fibers q).Sections) : ModuleOf P ⟶ L :=
  ModuleCat.ofHom (F.fromSection (X := L)
    ⟨fun s => (z.val s).val,fun s t h => congrArg Subtype.val (z.prop s t h)⟩)

theorem sectionOfFiber_comp (z : (F.fibers q).Sections) : F.sectionOfFiber z ≫ q = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply F.ext_inclusion
  intro s
  change q (F.fromSection _ (F.inclusion s)) = F.inclusion s
  rw [fromSection_inclusion]
  exact (z.val s).prop

end Cotorsion.Generic.Presentation
