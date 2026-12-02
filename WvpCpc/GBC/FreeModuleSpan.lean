import WvpCpc.GBC.FreeModuleBasis
import WvpCpc.GBC.WordInduction

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

private def Contained (I S w : M) := ∀ v, r v (coefficients N I) →
  (∀ i, r i I → h.value v i ≠ N.zero → r i (h.range w) ∧ r (basis N I i) S) → r v S

private theorem contained_class (I S : M) : {w | Contained N I S w} ∈ classes := by
  obtain ⟨_,B,_,ev,_⟩ := (basis_class N (h.classMap_const I) h.classMap_id).onSet h I
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .allIn 7 (v 0) ((SetFormula.allIn 8 (v 1) (((SetFormula.eq (.app (v 7) (v 8)) (v 2)).imp .falsum).imp
    (.conj (.mem (v 8) (v 3)) (.mem (.app (v 4) (v 8)) (v 5))))).imp (.mem (v 7) (v 5)))
  let fs : Fin 6 → M → M := ![fun _ => coefficients N I,fun _ => I,fun _ => N.zero,h.range,fun _ => B,fun _ => S]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_range | exact h.classMap_const _)
  convert c using 1
  ext w
  simp only [Set.mem_setOf_eq,φ,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,v]
  change Contained N I S w ↔ ∀ t, r t (coefficients N I) → (∀ i, r i I → _ → r i (h.range w) ∧ r (h.value B i) S) → r t S
  unfold Contained
  constructor <;> intro H t ht supp <;> apply H t ht <;> intro i hi nz
  · exact ⟨(supp i hi nz).1,ev i hi ▸ (supp i hi nz).2⟩
  · exact ⟨(supp i hi nz).1,(ev i hi).symm ▸ (supp i hi nz).2⟩

/-- A coefficient vector is in every submodule containing the basis vectors of its support. -/
theorem mem_of_basis {I S : M} (sub : Closed (h:=h) S (N.fields) (fields N I))
    (v : Vector N I) (basis_mem : ∀ i : Point (r:=r) I, coeff N v i ≠ 0 → r (basisVector N i).1 S) : r v.1 S := by
  classical
  obtain ⟨_,w,hw,cover⟩ := (mem_carrier N.naturals _).1 v.2
  have generate : Contained N I S w := N.naturals.word_induction (contained_class N I S) (fun w fw => by
    intro x hx cond
    let t : Vector N I := ⟨x,hx⟩
    have e : t = 0 := ext N _ _ (fun i => by
      rw [coeff_zero]
      by_contra ne
      have nv : h.value x i.1 ≠ N.zero := fun eqn => ne (Subtype.ext eqn)
      obtain ⟨k,hk,_⟩ := (word_range fw).1 (cond _ i.2 nv).1
      exact h.not_mem_empty _ hk)
    change r t.1 S
    rw [e]
    exact sub.zero_mem) (fun n _ w fw ih => by
      intro x hx cond
      let t : Vector N I := ⟨x,hx⟩
      let i : Point (r:=r) I := ⟨_,h.value_mem fw ((h.mem_successor _ _).2 (Or.inl rfl))⟩
      let a := coeff N t i
      let u := a • basisVector N i
      have su : r u.1 S := by
        by_cases m : a = 0
        · exact (congrArg Subtype.val (show u = 0 by simp [u,m])).symm ▸ sub.zero_mem
        · exact sub.smul_mem _ a.2 _ (cond _ i.2 (fun e => m (Subtype.ext e))).2
      let y := t-u
      have ey (j : Point (r:=r) I) : coeff N y j = coeff N t j - a * (if i=j then 1 else 0) := by
        change coeff N (t + -u) j = _
        rw [coeff_add,coeff_neg,coeff_smul,coeff_basis,sub_eq_add_neg]
      have sy : r y.1 S := ih y.1 y.2 (fun j hj nz => by
        let k : Point (r:=r) I := ⟨j,hj⟩
        have ny : coeff N y k ≠ 0 := fun e => nz (congrArg Subtype.val e)
        have ik : i ≠ k := by
          intro e
          apply ny
          rw [← e,ey]
          simp [a]
        have eqn : coeff N y k = coeff N t k := by simp [ey,ik]
        have m := cond j hj (fun e => ny (eqn.trans (Subtype.ext e)))
        exact ⟨((NaturalNumbers.restrict_range_succ fw).1 m.1).resolve_left (fun e => ik (Subtype.ext e.symm)),m.2⟩)
      have e : y+u=t := sub_add_cancel t u
      change r t.1 S
      rw [← e]
      exact sub.add_mem _ sy _ su) hw
  exact generate v.1 v.2 (fun i hi nz => ⟨cover i hi nz,basis_mem ⟨i,hi⟩ (fun e => nz (congrArg Subtype.val e))⟩)

/-- If two homomorphisms agree on the generators in the support of a vector, the homomorphisms agree on the vector. -/
theorem linear_eq_of_support {I : M} {X : Fields M} {f g : M} (A : RightModule h (N.fields) X)
    (F : Linear h ((N.fields) 0) (fields N I) X f) (G : Linear h ((N.fields) 0) (fields N I) X g)
    (v : Vector N I) (agree : ∀ i : Point (r:=r) I, coeff N v i ≠ 0 → h.value f (basisVector N i).1 = h.value g (basisVector N i).1) :
    h.value f v.1 = h.value g v.1 :=
  ((mem_equalizer h).1 (mem_of_basis N (equalizer_closed h (module N I) A F G) v (fun i ne => (mem_equalizer h).2
    ⟨(basisVector N i).2,agree i ne⟩))).2

end
end Cotorsion.GBC.InternalModule.FreeModule
