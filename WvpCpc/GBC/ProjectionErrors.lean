import WvpCpc.GBC.CoefficientProjection
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (k : Coefficients h)
noncomputable section
open scoped Classical

private theorem different_class : {p : M | h.value (h.first (h.first p)) (h.second p) ≠
    h.value (h.second (h.first p)) (h.second p)} ∈ classes := h.class_neg
  (((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).equalizer h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second))

/-- The coordinates at which two coefficient vectors differ. -/
def errorSet (I y v : M) := h.classSection (different_class (h:=h)) (h.opair y v) I

theorem errorSet_class {I y v : M → M} (cI : h.ClassMap I) (cy : h.ClassMap y) (cv : h.ClassMap v) :
    h.ClassMap (fun p => errorSet (h:=h) (I p) (y p) (v p)) := h.classMap_classSection _ (cy.pair h cv) cI

theorem mem_errorSet {I y v i : M} : r i (errorSet (h:=h) I y v) ↔
    r i I ∧ h.value y i ≠ h.value v i := by simp [errorSet,h.mem_classSection]

theorem support_sub {I : M} (y v : Vector k I) :
    support k I (y-v).1 = errorSet (h:=h) I y.1 v.1 := by
  apply h.extensional
  intro i
  rw [mem_support k,mem_errorSet (h:=h)]
  apply and_congr_right
  intro mi
  let j : Point (r:=r) I := ⟨i,mi⟩
  have a : h.value (y-v).1 i ≠ k.zero ↔ coeff k (y-v) j ≠ 0 := not_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have b : h.value y.1 i ≠ h.value v.1 i ↔ coeff k y j ≠ coeff k v j := not_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have e : coeff k (y-v) j = coeff k y j - coeff k v j := by simp [sub_eq_add_neg]
  rw [a,b,e,sub_ne_zero]

theorem support_project_subset {I : M} (U : M) (y : Vector k I) :
    SubsetOf r (support k I (project k I U y.1)) U := by
  intro i mi
  obtain ⟨inI,nz⟩ := (mem_support k).1 mi
  by_contra no
  exact nz ((project_value k inI).trans (if_neg no))

theorem projection_error {I : M} (U : M) (y : Vector k I) :
    errorSet (h:=h) I y.1 (project k I U y.1) = h.diffSet (support k I y.1) U := by
  apply h.extensional
  intro i
  rw [mem_errorSet (h:=h),h.mem_diffSet,mem_support k]
  by_cases mi : r i I
  · by_cases ui : r i U <;> simp [mi,ui,project_value k mi]
  · simp [mi]

theorem projection_error_subset {I U : M} (y v : Vector k I) (sv : SubsetOf r (support k I v.1) U) :
    SubsetOf r (errorSet (h:=h) I y.1 (project k I U y.1)) (errorSet (h:=h) I y.1 v.1) := by
  intro i mi
  rw [projection_error k U y] at mi
  obtain ⟨nz,outside⟩ := h.mem_diffSet.1 mi
  obtain ⟨inI,yi⟩ := (mem_support k).1 nz
  have vi : h.value v.1 i=k.zero := by_contra (fun no => outside (sv _ ((mem_support k).2 ⟨inI,no⟩)))
  exact mem_errorSet.2 ⟨inI,fun e => yi (e.trans vi)⟩

/-- Among the vectors supported on U, projection uniquely minimizes the number
of coordinates in error, including for internally finite supports. -/
theorem unique_projection {I U : M} (y v : Vector k I) (sv : SubsetOf r (support k I v.1) U)
    (small : CardLE h (errorSet (h:=h) I y.1 v.1) (errorSet (h:=h) I y.1 (project k I U y.1))) :
    v=projectLinear k I U y := by
  let P := errorSet (h:=h) I y.1 (project k I U y.1)
  let E := errorSet (h:=h) I y.1 v.1
  let w := projectLinear k I U y
  have size (x : Vector k I) := support_sub k y x ▸ support_hasSize k (y-x).2
  have sP : k.naturals.HasSize P (k.naturals.finiteCard P) := size w
  have sE : k.naturals.HasSize E (k.naturals.finiteCard E) := size v
  have inc := ModelOps.inclusion_injection h (projection_error_subset k y v sv)
  obtain ⟨_,back⟩ := small
  have eqn : k.naturals.finiteCard P = k.naturals.finiteCard E :=
    ((k.naturals.hasSize_le_of_injection sP sE inc).resolve_left (NaturalNumbers.HasSize.not_lt_of_injection _ sE sP back))
  have onto := k.naturals.injection_onto_of_size sP (eqn.symm ▸ sE) inc
  have eP : SubsetOf r E P := by
    intro i mi
    obtain ⟨j,mj,vj⟩ := onto.onto i mi
    exact ((h.identity_value mj).symm.trans vj) ▸ mj
  apply ext k
  intro i
  apply Subtype.ext
  change h.value v.1 i.1 = h.value (project k I U y.1) i.1
  rw [project_value k i.2]
  by_cases inside : r i.1 U
  · rw [if_pos inside]
    by_contra ne
    have m := eP i.1 (mem_errorSet.2 ⟨i.2,Ne.symm ne⟩)
    change r i.1 (errorSet _ _ _) at m
    rw [projection_error k U y] at m
    exact (h.mem_diffSet.1 m).2 inside
  · rw [if_neg inside]
    exact by_contra (fun nz => inside (sv _ ((mem_support k).2 ⟨i.2,nz⟩)))

end
end Cotorsion.GBC.InternalModule.FreeModule
