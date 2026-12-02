import WvpCpc.GBC.FreeModuleSpan

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

def basisTable (I : M) := h.table (fun p => basis N (h.first p) (h.second p)) (basis_class N h.classMap_first h.classMap_second) I I
theorem basisTable_class : h.ClassMap (basisTable N) := (basis_class N h.classMap_first h.classMap_second).table h h.classMap_id
theorem basisTable_val {I i : M} (hi : r i I) : h.value (basisTable N I) i = basis N I i := by simp [basisTable,h.table_val _ _ _ _ hi]
theorem basisTable_function (I : M) : IsFunction r I (coefficients N I) (basisTable N I) := by
  obtain ⟨_,f,_⟩ := h.table_function (basis_class N h.classMap_first h.classMap_second) I I
  exact h.IsFunction_of_values f (fun i hi => basisTable_val N hi ▸ basis_mem N hi)

def PartialLift (I : M) (X : Fields M) (f s g : M) := Linear h ((N.fields) 0) (fields N I) X g ∧
  ∀ i, r i I → r i (h.range s) → h.value g (basis N I i) = h.value f i

private theorem partial_class (I : M) (X : Fields M) (f : M) : {s | ∃ g, PartialLift N I X f s g} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .ex 15 ((AlgebraFormula.linear.call [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 15]).conj
    (.allIn 16 (v 12) ((SetFormula.mem (v 16) (v 9)).imp (.eq (.app (v 15) (.app (v 10) (v 16))) (.app (v 11) (v 16))))))
  let fs : Fin 13 → M → M := ![fun _ => N.carrier,fun _ => coefficients N I,fun _ => zero N I,fun _ => add N I,fun _ => smul N I,
    fun _ => X 0,fun _ => X 1,fun _ => X 2,fun _ => X 3,h.range,fun _ => basisTable N I,fun _ => f,fun _ => I]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_range | exact h.classMap_const _)
  convert c using 1
  ext s
  simp only [φ,Set.mem_setOf_eq,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,interpret_linear,SetTerm.interpret,Function.update,v]
  have eta : ![X 0,X 1,X 2,X 3] = X := by funext k; fin_cases k <;> rfl
  change (∃ g, PartialLift N I X f s g) ↔ ∃ g, Linear h _ (fields N I) ![X 0,X 1,X 2,X 3] g ∧ ∀ i, r i I → r i (h.range s) → h.value g (h.value (basisTable N I) i) = h.value f i
  rw [eta]
  constructor <;> rintro ⟨g,F,ev⟩ <;> refine ⟨g,F,fun i hi mem => ?_⟩
  · rw [basisTable_val N hi]; exact ev i hi mem
  · rw [← basisTable_val N hi]; exact ev i hi mem

private theorem update {I : M} {X : Fields M} (A : RightModule h (N.fields) X)
    {g : M} (G : Linear h ((N.fields) 0) (fields N I) X g) (i : Point (r:=r) I) (y : A.toAdditive.Element) :
    ∃ t, Linear h ((N.fields) 0) (fields N I) X t ∧ h.value t (basisVector N i).1 = y.1 ∧
      ∀ j : Point (r:=r) I, i ≠ j → h.value t (basisVector N j).1 = h.value g (basisVector N j).1 := by
  classical
  letI := N.moduleOfPoints A
  let L : Vector N I →ₗ[N.Element] A.toAdditive.Element :=
    { toFun := fun v => ⟨_,h.value_mem G.func v.2⟩
      map_add' := fun x y => Subtype.ext (G.map_add _ x.2 _ y.2)
      map_smul' := fun a x => Subtype.ext (G.map_smul _ a.2 _ x.2) }
  let d := y-L (basisVector N i)
  let u (v : Vector N I) := L v + (coeff N v i) • d
  let a := (h.classMap_const g).apply h h.classMap_id
  let b := ((h.classMap_const (X 3)).apply h (h.classMap_id.apply h (h.classMap_const i.1))).apply h (h.classMap_const d.1)
  obtain ⟨_,t,ft,et,_⟩ := (((h.classMap_const (X 2)).apply h a).apply h b).onSet h (coefficients N I)
  have val (v : Vector N I) : h.value t v.1 = (u v).1 := et _ v.2
  refine ⟨t,⟨h.IsFunction_of_values ft (fun x hx => val ⟨x,hx⟩ ▸ (u ⟨x,hx⟩).2),fun x hx z hz => ?_,fun b hb x hx => ?_⟩,?_,?_⟩
  · let v : Vector N I := ⟨x,hx⟩
    let w : Vector N I := ⟨z,hz⟩
    change h.value t (v+w).1 = h.bin (X 2) (h.value t v.1) (h.value t w.1)
    rw [val,val,val]
    apply congrArg Subtype.val (show u (v+w) = u v + u w by simp only [u,map_add,coeff_add,add_smul]; abel)
  · let c : N.Element := ⟨b,hb⟩
    let v : Vector N I := ⟨x,hx⟩
    change h.value t (c • v).1 = h.bin (X 3) c.1 (h.value t v.1)
    rw [val,val]
    exact congrArg Subtype.val (show u (c • v) = c • u v by simp [u,coeff_smul,mul_smul,smul_add])
  · rw [val]
    exact congrArg Subtype.val (show u (basisVector N i) = y by simp [u,d,coeff_basis])
  · intro j ne
    rw [val]
    exact congrArg Subtype.val (show u (basisVector N j) = L (basisVector N j) by simp [u,coeff_basis,ne,Ne.symm ne])

/-- Prescribed images on the basis of any internal finite support extend to an internal linear map. -/
theorem partial_lift {I : M} {X : Fields M} (A : RightModule h (N.fields) X)
    {f w : M} (ff : IsFunction r I (X 0) f) (hw : r w (N.naturals.words I)) : ∃ g, PartialLift N I X f w g :=
  N.naturals.word_induction (partial_class N I X f) (fun t ft => ⟨_,zero_linear h (module N I) A,fun i _ m => by
    obtain ⟨k,hk,_⟩ := (word_range ft).1 m
    exact (h.not_mem_empty _ hk).elim⟩) (fun n _ t ft ih => by
      obtain ⟨g,G,ev⟩ := ih
      let i : Point (r:=r) I := ⟨_,h.value_mem ft ((h.mem_successor _ _).2 (Or.inl rfl))⟩
      obtain ⟨k,K,ei,ej⟩ := update N A G i ⟨_,h.value_mem ff i.2⟩
      refine ⟨k,K,fun j hj mem => ?_⟩
      by_cases e : i.1=j
      · exact e ▸ ei
      · exact (ej ⟨j,hj⟩ (fun p => e (congrArg Subtype.val p))).trans
          (ev j hj (((NaturalNumbers.restrict_range_succ ft).1 mem).resolve_left (fun p => e p.symm)))) hw

end
end Cotorsion.GBC.InternalModule.FreeModule
