import WvpCpc.GBC.PointedEvaluation

namespace Cotorsion.GBC.InternalModule.ContractedMonoidRing
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h) (S : MaterialMonoidWithZero h)
noncomputable section

def scalar (s : M) := h.bin (FreeModule.smul N S.basis) s (Algebra.unit (N:=N) (S:=S)).1
theorem scalar_class : h.ClassMap (scalar N S) := ((h.classMap_const _).apply h h.classMap_id).apply h (h.classMap_const _)

theorem scalar_mem {a : M} (ha : r a N.carrier) : r (scalar N S a) (FreeModule.coefficients N S.basis) :=
  h.bin_mem (FreeModule.module N S.basis).smul_func ha (Algebra.unit (N:=N) (S:=S)).2

def scalars := h.table (scalar N S ∘ h.second) (h.classMap_second.comp h (scalar_class N S)) h.emptySet N.carrier
theorem scalars_val {s : M} (hs : r s N.carrier) : h.value (scalars N S) s = scalar N S s := by
  simp only [scalars,h.table_val _ _ _ _ hs,Function.comp_apply,h.second_pair]

theorem scalars_func : IsFunction r N.carrier (FreeModule.coefficients N S.basis) (scalars N S) := by
  apply h.IsFunction_of_values (h.table_function (h.classMap_second.comp h (scalar_class N S)) h.emptySet N.carrier).choose_spec.1
  intro x hx
  change r (h.value (scalars N S) x) _
  rw [scalars_val N S hx]
  exact scalar_mem N S hx

variable {S} (A : Algebra N S)

theorem scalar_zero : scalar N S N.zero = A.fields 1 :=
  congrArg Subtype.val (zero_smul N.Element (Algebra.unit (N:=N) (S:=S)))
theorem scalar_one : scalar N S N.one = A.fields 2 :=
  congrArg Subtype.val (one_smul N.Element (Algebra.unit (N:=N) (S:=S)))
theorem scalar_add (a b : N.Element) :
    scalar N S (h.bin N.add a.1 b.1)= h.bin (A.fields 3) (scalar N S a.1) (scalar N S b.1) :=
  congrArg Subtype.val (add_smul a b (Algebra.unit (N:=N) (S:=S)))
theorem scalar_mul (a b : N.Element) :
    scalar N S (h.bin N.mul a.1 b.1)=h.bin (A.fields 4) (scalar N S a.1) (scalar N S b.1) := by
  let u := Algebra.unit (N:=N) (S:=S)
  apply Eq.trans _ (A.B.value (a • u) (b • u)).symm
  change ((a*b) • u).1 = (A.B.op (a • u) (b • u)).1
  apply congrArg Subtype.val
  change (a*b) • u = A.B.op.flip (b • u) (a • u)
  rw [map_smul]
  change (a*b) • u = a • A.B.op u (b • u)
  rw [A.one_mul,mul_smul]

def restrict (X : Fields M) : Fields M := ![X 0,X 1,X 2,h.compose (scalars N S) (X 3)]

theorem restrict_value {s : M} (hs : r s N.carrier) (X : Fields M) (x : M) :
    h.bin (restrict (S:=S) N X 3) s x = h.bin (X 3) (scalar N S s) x :=
  congrArg (fun t => h.value t x) ((h.compose_value (scalars_func N S) hs).trans (congrArg (h.value (X 3)) (scalars_val N S hs)))

/-- Restriction of scalars from the contracted monoid ring to its coefficient ring. -/
theorem restrict_module {X : Fields M} (B : RightModule h A.fields X) : RightModule h N.fields (restrict (S:=S) N X) := by
  refine ⟨B.toAdditive,h.compose_function (scalars_func N S) B.smul_func,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [restrict_value N N.axioms.one_mem,scalar_one N A]
    exact B.one_smul x hx
  · intro a ha b hb x hx
    have ab := h.bin_mem N.axioms.mul_func hb ha
    rw [restrict_value N ab,restrict_value N ha,restrict_value N hb,scalar_mul N A (⟨b,hb⟩ : N.Element) (⟨a,ha⟩ : N.Element)]
    exact B.mul_smul _ (scalar_mem N S ha) _ (scalar_mem N S hb) _ hx
  · intro s hs x hx y hy
    rw [restrict_value N hs,restrict_value N hs,restrict_value N hs]
    exact B.smul_add _ (scalar_mem N S hs) _ hx _ hy
  · intro s hs
    rw [restrict_value N hs]
    exact B.smul_zero _ (scalar_mem N S hs)
  · intro a ha b hb x hx
    rw [restrict_value N (h.bin_mem N.axioms.add_func ha hb),restrict_value N ha,restrict_value N hb,
      scalar_add N A (⟨a,ha⟩ : N.Element) (⟨b,hb⟩ : N.Element)]
    exact B.add_smul _ (scalar_mem N S ha) _ (scalar_mem N S hb) _ hx
  · intro x hx
    rw [restrict_value N N.axioms.zero_mem,scalar_zero N A]
    exact B.zero_smul _ hx

theorem restrict_linear {P : PointedRightAction S} (E : P.Extension N) {X : Fields M} {f : M}
    (lin : Linear h (A.fields 0) E.fields X f) : Linear h N.carrier (FreeModule.fields N P.basis) (restrict (S:=S) N X) f := by
  refine ⟨lin.func,lin.map_add,?_⟩
  intro a ha x hx
  let s : N.Element := ⟨a,ha⟩
  let v : Vector N P.basis := ⟨x,hx⟩
  let u := Algebra.unit (N:=N) (S:=S)
  have eq := (E.B.value (s • u) v).trans (congrArg Subtype.val (E.coefficient_action N s v))
  rw [restrict_value N ha]
  exact (congrArg (h.value f) eq.symm).trans (lin.map_smul _ (scalar_mem N S ha) _ hx)

end
end Cotorsion.GBC.InternalModule.ContractedMonoidRing
