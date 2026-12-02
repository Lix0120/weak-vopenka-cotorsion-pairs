import WvpCpc.GBC.FreeModuleSupport

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (k : Coefficients h)
noncomputable section
open scoped Classical

def push {I J f : M} (ff : IsFunction r I J f) : Map k I J := mapOfCode k (map_linear k ff)

theorem coded_push {I J f : M} (ff : IsFunction r I J f) : Coded k (push k ff) := coded_mapOfCode k _

theorem push_basis {I J f : M} (ff : IsFunction r I J f) (i : Point (r:=r) I) :
    push k ff (basisVector k i)=basisVector k ⟨h.value f i.1,h.value_mem ff i.2⟩ := Subtype.ext (map_basis k ff i.2)

theorem Coded.eq_on_support {I J : M} {F G : Map k I J} (cF : Coded k F) (cG : Coded k G)
    (v : Vector k I) (agree : ∀ i : Point (r:=r) I, r i.1 (support k I v.1) → F (basisVector k i)=G (basisVector k i)) :
    F v=G v := by
  obtain ⟨f,Ff,ef⟩ := cF
  obtain ⟨g,Gg,eg⟩ := cG
  exact Subtype.ext ((ef v).symm.trans ((linear_eq_of_support k (module k J) Ff Gg v (fun i nz =>
    (ef _).trans ((congrArg Subtype.val (agree i ((mem_support k).2 ⟨i.2,fun e => nz (Subtype.ext e)⟩))).trans (eg _).symm))).trans (eg v)))

theorem partial_basis {I J A : M} {q : M → M} (cq : h.ClassMap q) (valid : ∀ i, r i A → r (q i) J) :
    ∃ L : Map k I J, Coded k L ∧ ∀ i : Point (r:=r) I, ∀ mi : r i.1 A,
      L (basisVector k i)=basisVector k ⟨q i.1,valid i.1 mi⟩ := by
  let b (i : M) := if r i A then basis k J (q i) else zero k J
  have cb : h.ClassMap b := Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const A))
    (basis_class k (h.classMap_const _) cq) (h.classMap_const _)
  obtain ⟨_,f,ff,ev,_⟩ := cb.onSet h I
  have vf : IsFunction r I (coefficients k J) f := h.IsFunction_of_values ff (fun i hi => by
    rw [ev i hi]
    unfold b
    split_ifs with m
    · exact basis_mem k (valid _ m)
    · exact zero_mem k _)
  have L := lift_spec k (module k J) vf
  exact ⟨mapOfCode k L.1,coded_mapOfCode k L.1,fun i hi => Subtype.ext ((L.2 i.1 i.2).trans ((ev i.1 i.2).trans (if_pos hi)))⟩

theorem eq_zero_of_injective_on_support {I J f : M} (ff : IsFunction r I J f) (v : Vector k I)
    (inj : ∀ i, r i (support k I v.1) → ∀ j, r j (support k I v.1) → h.value f i=h.value f j → i=j)
    (z : push k ff v=0) : v=0 := by
  let A := support k I v.1
  have cf := (h.classMap_const f).apply h h.classMap_id
  obtain ⟨q,cq,inv⟩ := ModelOps.partial_inverse h cf A
  have qr (j : M) (hj : r j (h.image f A)) := inv j ((h.mem_image).1 hj)
  obtain ⟨L,cL,eL⟩ := partial_basis k (I:=J) cq (fun j hj => ((mem_support k).1 (qr j hj).1).1)
  have e := (cL.comp k (coded_push k ff)).eq_on_support k (coded_id k I) v (fun i hi => by
    have fi := h.mem_image.2 (show ∃ x, r x A ∧ h.value f x=h.value f i.1 from ⟨i.1,hi,rfl⟩)
    have qi := qr _ fi
    change L (push k ff (basisVector k i))=basisVector k i
    rw [push_basis k ff i,eL _ fi]
    exact congrArg (basisVector k) (Subtype.ext (inj _ qi.1 _ hi qi.2)))
  change L (push k ff v)=v at e
  exact e.symm.trans (z ▸ L.map_zero)

end
end Cotorsion.GBC.InternalModule.FreeModule
