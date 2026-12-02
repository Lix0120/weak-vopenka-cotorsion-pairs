import WvpCpc.GBC.FreeModuleOperations

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

def fields (I : M) : Fields M := ![coefficients N I,zero N I,add N I,smul N I]

theorem fields_class (k : Fin 4) : h.ClassMap (fun I => fields N I k) := by
  fin_cases k
  · exact carrier_class N.naturals _
  · exact zero_class N
  · exact add_class N
  · exact smul_class N

instance {I : M} : Neg (Vector N I) := ⟨fun x => (-1 : N.Element) • x⟩
@[simp] theorem coeff_neg {I : M} (x : Vector N I) (i : Point (r:=r) I) : coeff N (-x) i = -coeff N x i := by
  change coeff N ((-1 : N.Element) • x) i = _
  simp

instance {I : M} : AddCommGroup (Vector N I) := by
  letI : AddGroup (Vector N I) := AddGroup.ofLeftAxioms
    (fun x y z => ext N _ _ (fun i => by simp only [coeff_add,add_assoc]))
    (fun x => ext N _ _ (fun i => by simp))
    (fun x => ext N _ _ (fun i => by simp))
  exact {add_comm := fun x y => ext N _ _ (fun i => by simp only [coeff_add,add_comm])}

instance {I : M} : Module (N.Element) (Vector N I) where
  one_smul x := ext N _ _ (fun i => by simp)
  mul_smul a b x := ext N _ _ (fun i => by simp [mul_assoc])
  smul_add a x y := ext N _ _ (fun i => by simp [mul_add])
  smul_zero a := ext N _ _ (fun i => by simp)
  add_smul a b x := ext N _ _ (fun i => by simp [add_mul])
  zero_smul x := ext N _ _ (fun i => by simp)

/-- The finitely supported coefficient functions with pointwise addition and integer multiplication. -/
theorem module (I : M) : RightModule h (N.fields) (fields N I) := by
  let V := Vector N I
  let Z := N.Element
  refine ⟨⟨zero_mem N I,add_function N I,fun x hx y hy z hz => ?_,fun x hx => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩,
    smul_function N I,fun x hx => ?_,fun a ha b hb x hx => ?_,fun a ha x hx y hy => ?_,fun a ha => ?_,
    fun a ha b hb x hx => ?_,fun x hx => ?_⟩
  · exact congrArg Subtype.val (add_assoc (⟨x,hx⟩ : V) ⟨y,hy⟩ ⟨z,hz⟩)
  · exact congrArg Subtype.val (zero_add (⟨x,hx⟩ : V))
  · let v : V := ⟨x,hx⟩
    exact ⟨(-v).1,(-v).2,congrArg Subtype.val (neg_add_cancel v)⟩
  · exact congrArg Subtype.val (add_comm (⟨x,hx⟩ : V) ⟨y,hy⟩)
  · exact congrArg Subtype.val (one_smul Z (⟨x,hx⟩ : V))
  · let d : Z := ⟨a,ha⟩
    let e : Z := ⟨b,hb⟩
    let v : V := ⟨x,hx⟩
    exact congrArg Subtype.val (show (e*d) • v = d • e • v by rw [mul_comm e d,mul_smul])
  · exact congrArg Subtype.val (smul_add (M:=N.Element) (A:=Vector N I) (⟨a,ha⟩ : N.Element) (⟨x,hx⟩ : Vector N I) (⟨y,hy⟩ : Vector N I))
  · exact congrArg Subtype.val (smul_zero (M:=N.Element) (A:=Vector N I) (⟨a,ha⟩ : N.Element))
  · exact congrArg Subtype.val (add_smul (R:=N.Element) (M:=Vector N I) (⟨a,ha⟩ : N.Element) (⟨b,hb⟩ : N.Element) (⟨x,hx⟩ : Vector N I))
  · exact congrArg Subtype.val (zero_smul Z (⟨x,hx⟩ : V))

open Classical in
private def deltaValue (p : M) := if h.first p = h.second p then N.one else N.zero

private theorem deltaValue_class : h.ClassMap (deltaValue N) := by
  classical
  exact Model.ClassMap.ite h (h.classMap_first.equalizer h h.classMap_second) (h.classMap_const _) (h.classMap_const _)

def basis (I i : M) := h.table (deltaValue N) (deltaValue_class N) i I

theorem basis_class {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) : h.ClassMap (fun p => basis N (a p) (b p)) :=
  (deltaValue_class N).table_params h cb ca

open Classical in
theorem basis_val {I i j : M} (hj : r j I) : h.value (basis N I i) j = if i=j then N.one else N.zero := by
  simp [basis,h.table_val _ _ _ _ hj,deltaValue]

theorem basis_mem {I i : M} (hi : r i I) : r (basis N I i) (coefficients N I) := by
  classical
  obtain ⟨_,f,_⟩ := h.table_function (deltaValue_class N) i I
  obtain ⟨w,hw,mem⟩ := singleton_word N.naturals hi
  refine (mem_carrier N.naturals _).2 ⟨h.IsFunction_of_values f (fun j hj => ?_),w,hw,fun j hj ne => ?_⟩
  · change r (h.value (basis N I i) j) _
    rw [basis_val N hj]
    split
    · exact (N.axioms).one_mem
    · exact (N.axioms).zero_mem
  · by_cases e : i=j
    · exact e ▸ mem
    · exact (ne (by simp [basis_val N hj,e])).elim

def basisVector {I : M} (i : Point (r:=r) I) : Vector N I := ⟨_,basis_mem N i.2⟩

open Classical in
theorem coeff_basis {I : M} (i j : Point (r:=r) I) : coeff N (basisVector N i) j = if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j
    exact Subtype.ext (by simp [coeff,basisVector,basis_val N i.2]; rfl)
  · have ne : i.1 ≠ j.1 := fun p => e (Subtype.ext p)
    exact Subtype.ext (by simp [coeff,basisVector,basis_val N j.2,e,ne]; rfl)

end
end Cotorsion.GBC.InternalModule.FreeModule
