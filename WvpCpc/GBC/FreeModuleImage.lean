import WvpCpc.GBC.FreeModuleInjections

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (k : Coefficients h)
noncomputable section
open scoped Classical

theorem lift_of_support_in_range {I J f : M} (ff : IsFunction r I J f) (v : Vector k J)
    (cover : ∀ j : Point (r:=r) J, coeff k v j ≠ 0 → ∃ i, r i I ∧ h.value f i=j.1) :
    ∃ w, r w (coefficients k I) ∧ h.value (map k I J f) w=v.1 := by
  obtain ⟨u,cu,inv⟩ := ModelOps.partial_inverse h ((h.classMap_const f).apply h h.classMap_id) I
  let b (j : M) := if r (u j) I then basis k I (u j) else zero k I
  have cb : h.ClassMap b := Model.ClassMap.ite h (cu.membership h (h.classMap_const I))
    (basis_class k (h.classMap_const I) cu) (h.classMap_const _)
  obtain ⟨_,t,ft,et,_⟩ := cb.onSet h J
  have tt : IsFunction r J (coefficients k I) t := h.IsFunction_of_values ft (fun j mj => by
    rw [et j mj]
    unfold b
    split_ifs with mi
    · exact basis_mem k mi
    · exact zero_mem k I)
  have G := lift_spec k (module k I) tt
  have F := map_linear k ff
  let H := G.1.compose h (module k J) F
  let E := Linear.identity h _ (module k J)
  refine ⟨_,h.value_mem G.1.func v.2,(h.compose_value G.1.func v.2).symm.trans
    ((linear_eq_of_support k (module k J) H E v ?_).trans (h.identity_value v.2))⟩
  intro j nz
  have e := inv j.1 (cover j nz)
  rw [h.compose_value G.1.func (basisVector k j).2,h.identity_value (show r (basisVector k j).1 (fields k J 0) from (basisVector k j).2)]
  change h.value (map k I J f) (h.value (lift k J (fields k I) t) (basis k J j.1))=basis k J j.1
  rw [G.2 j.1 j.2,et j.1 j.2,show b j.1=basis k I (u j.1) from if_pos e.1,map_basis k ff e.1]
  exact congrArg (basis k J) e.2

end
end Cotorsion.GBC.InternalModule.FreeModule
