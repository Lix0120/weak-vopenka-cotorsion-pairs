import WvpCpc.GBC.PointedModuleMaps

namespace Cotorsion.GBC.InternalModule.PointedRightAction
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
variable {S : MaterialMonoidWithZero h} {P Q : PointedRightAction S}
noncomputable section
namespace Extension
variable (E : P.Extension N) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)

theorem coefficient_action (s : N.Element) (v : Vector N P.basis) :
    E.B.op (s • ContractedMonoidRing.Algebra.unit (N:=N) (S:=S)) v = s • v := by
  change E.B.op.flip v (s • _) = _
  rw [map_smul]
  exact congrArg (s • ·) (E.one v)

theorem coefficient_linear {g : M} (G : Linear h (A.fields 0) E.fields F.fields g) :
    Linear h N.carrier (FreeModule.fields N P.basis) (FreeModule.fields N Q.basis) g := by
  refine ⟨G.func,G.map_add,fun a ha x hx => ?_⟩
  let s : N.Element := ⟨a,ha⟩
  let u := s • ContractedMonoidRing.Algebra.unit (N:=N) (S:=S)
  let v : Vector N P.basis := ⟨x,hx⟩
  let w : Vector N Q.basis := ⟨h.value g x,h.value_mem G.func hx⟩
  have e := (E.B.value u v).trans (congrArg Subtype.val (E.coefficient_action N s v))
  have f := (F.B.value u w).trans (congrArg Subtype.val (F.coefficient_action N s w))
  exact (congrArg (h.value g) e.symm).trans ((G.map_smul u.1 u.2 _ hx).trans f)

theorem hom_ext {f g : M} (ff : Linear h (A.fields 0) E.fields F.fields f)
    (fg : Linear h (A.fields 0) E.fields F.fields g)
    (eq : ∀ x : Point (r:=r) P.basis, h.value f (basisVector N x).1 = h.value g (basisVector N x).1) : f = g := by
  apply h.function_ext ff.func fg.func
  intro x hx
  exact linear_eq_of_support N (FreeModule.module N Q.basis) (E.coefficient_linear N F A ff)
    (E.coefficient_linear N F A fg) ⟨x,hx⟩ (fun i _ => eq i)

structure Values (t : M) : Prop where
  func : IsFunction r P.carrier (coefficients N Q.basis) t
  zero : h.value t P.zero = FreeModule.zero N Q.basis
  restrict : ∀ s, (hs : r s S.carrier) → ∀ x, (hx : r x P.carrier) →
    h.value t (P.act s x) = h.bin F.B.table (ContractedMonoidRing.elem N S s) (h.value t x)

theorem hom_of_values {t : M} (T : Values N F (P:=P) t) :
    ∃! g, Linear h (A.fields 0) E.fields F.fields g ∧
      ∀ x, (hx : r x P.carrier) → h.value g (P.elem N x) = h.value t x := by
  obtain ⟨_,a,fa,ev,_⟩ := ((h.classMap_const t).apply h h.classMap_id).onSet h P.basis
  have fa' := h.IsFunction_of_values fa (fun x hx => (ev x hx).symm ▸ h.value_mem T.func ((P.nonzero _).1 hx).1)
  let g := lift N P.basis (FreeModule.fields N Q.basis) a
  have fg := lift_spec N (FreeModule.module N Q.basis) fa'
  let L := mapOfCode N fg.1
  have val (x : M) (hx : r x P.carrier) : (L (P.vector N x hx)).1 = h.value t x := by
    by_cases e : x = P.zero
    · subst x
      rw [P.vector_zero,map_zero]
      exact T.zero.symm
    · let k : Point (r:=r) P.basis := ⟨x,(P.nonzero _).2 ⟨hx,e⟩⟩
      rw [P.vector_basis N k hx]
      exact (fg.2 x k.2).trans (ev x k.2)
  have lg : Linear h (A.fields 0) E.fields F.fields g := by
    apply E.linear_of_basis N F A fg.1
    intro i x
    have hi := ((S.nonzero _).1 i.2).1
    have hx := ((P.nonzero _).1 x.2).1
    change L (E.B.op (basisVector N i) (basisVector N x)) = F.B.op (basisVector N i) (L (basisVector N x))
    rw [← ContractedMonoidRing.vector_basis N S i hi,← P.vector_basis N x hx,E.on_action]
    apply Subtype.ext
    exact (val _ (P.closed hi hx)).trans ((T.restrict i.1 hi x.1 hx).trans ((congrArg (h.bin F.B.table _) (val _ hx).symm).trans (F.B.value (ContractedMonoidRing.vector N S i.1 hi) (L (P.vector N x.1 hx)))))
  refine ⟨g,⟨lg,val⟩,?_⟩
  rintro f ⟨lf,vf⟩
  apply E.hom_ext N F A lf lg
  intro x
  have hx := ((P.nonzero _).1 x.2).1
  rw [← P.vector_basis N x hx]
  exact (vf x.1 hx).trans (val _ hx).symm

/-- Evaluation on all generators, including the base point. -/
def evaluate (g : M) :=
  h.table (fun p => h.value (h.first p) (P.elem N (h.second p)))
    (h.classMap_first.apply h (h.classMap_second.comp h (P.elem_class N))) g P.carrier

theorem evaluate_value (g : M) (x : M) (hx : r x P.carrier) :
    h.value (evaluate (P:=P) N g) x = h.value g (P.elem N x) := by
  simp only [evaluate,h.table_val _ _ _ _ hx,h.first_pair,h.second_pair]

theorem values_of_hom {g : M} (G : Linear h (A.fields 0) E.fields F.fields g) :
    Values N F (P:=P) (evaluate (P:=P) N g) := by
  have ft := (h.table_function (h.classMap_first.apply h (h.classMap_second.comp h (P.elem_class N))) g P.carrier).choose_spec.1
  refine ⟨h.IsFunction_of_values ft (fun x hx => (evaluate_value N g x hx).symm ▸ h.value_mem G.func (P.elem_mem N hx)),?_,?_⟩
  · rw [evaluate_value N g _ P.zero_mem]
    let L := mapOfCode N (E.coefficient_linear N F A G)
    exact congrArg Subtype.val (show L (P.vector N P.zero P.zero_mem)=0 by rw [P.vector_zero,map_zero])
  · intro s hs x hx
    rw [evaluate_value N g _ (P.closed hs hx),evaluate_value N g _ hx]
    let a := ContractedMonoidRing.vector N S s hs
    let v := P.vector N x hx
    have ev := (E.B.value a v).trans (congrArg Subtype.val (E.on_action _ hs _ hx))
    exact (congrArg (h.value g) ev.symm).trans (G.map_smul a.1 a.2 v.1 v.2)

/-- Homomorphisms of the contracted modules correspond to internal equivariant values on the generators. -/
def homEquiv : {g // Linear h (A.fields 0) E.fields F.fields g} ≃ {t // Values N F (P:=P) t} where
  toFun g := ⟨evaluate (P:=P) N g.1,E.values_of_hom N F A g.2⟩
  invFun t := ⟨_,(E.hom_of_values N F A t.2).choose_spec.1.1⟩
  left_inv g := Subtype.ext ((E.hom_of_values N F A (E.values_of_hom N F A g.2)).choose_spec.2 _ ⟨g.2,
    fun x hx => (evaluate_value N g.1 x hx).symm⟩).symm
  right_inv t := by
    apply Subtype.ext
    let H := E.hom_of_values N F A t.2
    apply h.function_ext (E.values_of_hom N F A H.choose_spec.1.1).func t.2.func
    intro x hx
    exact (evaluate_value N H.choose x hx).trans (H.choose_spec.1.2 x hx)

end Extension
end
end Cotorsion.GBC.InternalModule.PointedRightAction
