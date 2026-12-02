import WvpCpc.GBC.MaximalSupport

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (k : Coefficients h)
noncomputable section
open scoped Classical

private def projectedCoeff (p : M) := if r (h.second p) (h.first (h.first p)) then
  h.value (h.second (h.first p)) (h.second p) else k.zero

private theorem projectedCoeff_class : h.ClassMap (projectedCoeff k) := by
  simpa only [projectedCoeff,dite_eq_ite,Function.comp_def] using Model.ClassMap.ite h
    (h.classMap_second.membership h (h.classMap_first.comp h h.classMap_first))
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second) (h.classMap_const k.zero)

/-- Projection onto the coordinates in U. -/
def project (I U v : M) := h.table (projectedCoeff k) (projectedCoeff_class k) (h.opair U v) I

theorem project_class {I U v : M → M} (cI : h.ClassMap I) (cU : h.ClassMap U) (cv : h.ClassMap v) :
    h.ClassMap (fun p => project k (I p) (U p) (v p)) := (projectedCoeff_class k).table_params h (cU.pair h cv) cI

theorem project_value {I U v i : M} (hi : r i I) :
    h.value (project k I U v) i = if r i U then h.value v i else k.zero := by
  simp only [project,h.table_val _ _ _ _ hi,projectedCoeff,h.first_pair,h.second_pair]

theorem project_mem {I v : M} (U : M) (hv : r v (coefficients k I)) : r (project k I U v) (coefficients k I) := by
  obtain ⟨fv,w,mw,supp⟩ := (mem_carrier k.naturals _).1 hv
  obtain ⟨_,f,_⟩ := h.table_function (projectedCoeff_class k) (h.opair U v) I
  refine (mem_carrier k.naturals _).2 ⟨h.IsFunction_of_values f (fun i hi => ?_),w,mw,fun i hi nz => ?_⟩
  · change r (h.value (project k I U v) i) _
    rw [project_value k hi]
    split_ifs
    · exact h.value_mem fv hi
    · exact k.axioms.zero_mem
  · rw [project_value k hi] at nz
    split_ifs at nz
    · exact supp i hi nz
    · exact (nz rfl).elim

private def projection {I : M} (U : M) (v : Vector k I) : Vector k I := ⟨_,project_mem k U v.2⟩

private theorem coeff_projection {I : M} (U : M) (v : Vector k I) (i : Point (r := r) I) :
    coeff k (projection k U v) i = if r i.1 U then coeff k v i else 0 := by
  apply Subtype.ext
  by_cases m : r i.1 U <;> simpa [m] using project_value k (U := U) (v := v.1) i.2

def projectLinear (I U : M) : Map k I I where
  toFun := projection k U
  map_add' v w := ext k _ _ (fun i => by by_cases m : r i.1 U <;> simp [coeff_projection, m])
  map_smul' a v := ext k _ _ (fun i => by by_cases m : r i.1 U <;> simp [coeff_projection, m])

theorem coeff_project {I : M} (U : M) (v : Vector k I) (i : Point (r := r) I) :
    coeff k (projectLinear k I U v) i = if r i.1 U then coeff k v i else 0 := coeff_projection k U v i

theorem project_coded (I U : M) : Coded k (projectLinear k I U) :=
  Coded.of_class k _ (project_class k (h.classMap_const I) (h.classMap_const U) h.classMap_id) (fun _ => rfl)

theorem project_basis {I : M} (U : M) (i : Point (r := r) I) :
    projectLinear k I U (basisVector k i) = if r i.1 U then basisVector k i else 0 := by
  apply ext k
  intro j
  rw [coeff_project]
  by_cases e : i = j
  · subst j
    by_cases m : r i.1 U <;> simp [m]
  · by_cases m : r i.1 U <;> by_cases n : r j.1 U <;> simp [coeff_basis,e,m,n]

theorem project_idem {I U : M} (v : Vector k I) :
    projectLinear k I U (projectLinear k I U v) = projectLinear k I U v := by
  apply ext k
  intro i
  by_cases hi : r i.1 U <;> simp [coeff_project,hi]

theorem project_nested {I U V : M} (uv : ∀ i, r i I → r i U → r i V) (v : Vector k I) :
    projectLinear k I U (projectLinear k I V v) = projectLinear k I U v := by
  apply ext k
  intro i
  by_cases hi : r i.1 U
  · simp only [coeff_project,if_pos hi,if_pos (uv _ i.2 hi)]
  · simp only [coeff_project,if_neg hi]

theorem project_eq_zero_iff {I U : M} (v : Vector k I) :
    projectLinear k I U v = 0 ↔ ∀ i, r i (support k I v.1) → ¬r i U := by
  constructor
  · intro e i hi mi
    obtain ⟨iI,nz⟩ := (mem_support k).1 hi
    let j : Point (r := r) I := ⟨i,iI⟩
    have eq : coeff k (projectLinear k I U v) j = coeff k 0 j := congrArg (fun w => coeff k w j) e
    rw [coeff_project,if_pos mi,coeff_zero] at eq
    exact nz (congrArg Subtype.val eq)
  · intro vanish
    apply ext k
    intro i
    rw [coeff_project,coeff_zero]
    by_cases m : r i.1 U
    · rw [if_pos m]
      apply Subtype.ext
      by_contra nz
      exact vanish i.1 ((mem_support k).2 ⟨i.2,nz⟩) m
    · exact if_neg m

/-- Projection commutes with a coded linear map that sends basis vectors to zero
or to basis vectors in the corresponding parts. -/
theorem project_commutes {I J U V : M} {L : Map k I J} (coded : Coded k L)
    (gen : ∀ i : Point (r := r) I, L (basisVector k i) = 0 ∨
      ∃ j : Point (r := r) J, L (basisVector k i) = basisVector k j ∧ (r i.1 U ↔ r j.1 V))
    (x : Vector k I) : projectLinear k J V (L x) = L (projectLinear k I U x) := by
  have eq := Coded.ext k ((project_coded k J V).comp k coded) (coded.comp k (project_coded k I U)) (fun i => by
    simp only [LinearMap.comp_apply]
    rw [project_basis]
    rcases gen i with z | ⟨j,eq,iff⟩
    · by_cases m : r i.1 U <;> simp [m,z]
    · rw [eq,project_basis]
      by_cases m : r i.1 U
      · rw [if_pos m,if_pos (iff.1 m),eq]
      · rw [if_neg m,if_neg (fun h' => m (iff.2 h')),map_zero])
  exact LinearMap.congr_fun eq x

end
end Cotorsion.GBC.InternalModule.FreeModule
