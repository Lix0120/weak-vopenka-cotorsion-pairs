import WvpCpc.GBC.FreePartialLift

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

private def Agrees (I : M) (X : Fields M) (f v g : M) := Linear h (N.carrier) (fields N I) X g ∧
  ∀ i, r i I → h.value v i ≠ N.zero → h.value g (basis N I i) = h.value f i

private theorem agrees_class (I : M) (X : Fields M) (f : M) : {p | Agrees N I X f (h.first p) (h.second p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := (AlgebraFormula.linear.call [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9]).conj
    (.allIn 16 (v 10) (((SetFormula.eq (.app (v 11) (v 16)) (v 12)).imp .falsum).imp
      (.eq (.app (v 9) (.app (v 13) (v 16))) (.app (v 14) (v 16)))))
  let fs : Fin 15 → M → M := ![fun _ => N.carrier,fun _ => coefficients N I,fun _ => zero N I,fun _ => add N I,fun _ => smul N I,
    fun _ => X 0,fun _ => X 1,fun _ => X 2,fun _ => X 3,h.second,fun _ => I,h.first,fun _ => N.zero,fun _ => basisTable N I,fun _ => f]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second | exact h.classMap_const _)
  convert c using 1
  ext p
  simp only [Set.mem_setOf_eq,φ,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,interpret_linear,Function.update,v]
  have eta : ![X 0,X 1,X 2,X 3] = X := by funext k; fin_cases k <;> rfl
  change Agrees N I X f _ _ ↔ Linear h _ (fields N I) ![X 0,X 1,X 2,X 3] (h.second p) ∧ ∀ i, r i I → _ →
    h.value (h.second p) (h.value (basisTable N I) i) = h.value f i
  rw [eta]
  apply and_congr_right
  intro _
  constructor <;> intro ev i hi nz <;> simpa [basisTable_val N hi] using ev i hi nz

/-- Every internal function on the basis extends to a unique internal linear map. -/
theorem existsUnique_lift {I : M} {X : Fields M} (A : RightModule h (N.fields) X)
    {f : M} (ff : IsFunction r I (X 0) f) :
    ∃! g, Linear h (N.carrier) (fields N I) X g ∧ ∀ i, r i I → h.value g (basis N I i) = h.value f i := by
  classical
  let C := {p | Agrees N I X f (h.first p) (h.second p)}
  have rel (v g : M) : Rel r C v g ↔ Agrees N I X f v g := by simp [C,h.rel_iff]
  obtain ⟨pick,cp,ep⟩ := h.choiceMap (agrees_class N I X f)
  have chosen (v : Vector N I) : Agrees N I X f v.1 (pick v.1) := by
    obtain ⟨_,w,hw,cover⟩ := (mem_carrier N.naturals _).1 v.2
    obtain ⟨g,G,eg⟩ := partial_lift N A ff hw
    exact (rel v.1 _).1 (ep v.1 ⟨g,(rel v.1 g).2 ⟨G,fun i hi ne => eg i hi (cover i hi ne)⟩⟩)
  obtain ⟨_,g,F,eg,_⟩ := (cp.apply h h.classMap_id).onSet h (coefficients N I)
  have val (v : Vector N I) : h.value g v.1 = h.value (pick v.1) v.1 := eg _ v.2
  have match' (v : Vector N I) {t : M} (ft : Agrees N I X f v.1 t) : h.value g v.1 = h.value t v.1 :=
    (val v).trans (linear_eq_of_support N A (chosen v).1 ft.1 v (fun i nz =>
      ((chosen v).2 i.1 i.2 (fun e => nz (Subtype.ext e))).trans (ft.2 i.1 i.2 (fun e => nz (Subtype.ext e))).symm))
  have lin : Linear h (N.carrier) (fields N I) X g := by
    refine ⟨h.IsFunction_of_values F (fun x hx => val ⟨x,hx⟩ ▸ h.value_mem (chosen ⟨x,hx⟩).1.func hx),?_,?_⟩
    · intro x hx y hy
      let v : Vector N I := ⟨x,hx⟩
      let u : Vector N I := ⟨y,hy⟩
      obtain ⟨w,hw,cover⟩ := common_support N.naturals _ hx hy
      obtain ⟨t,ft,et⟩ := partial_lift N A ff hw
      have V := match' v (t:=t) ⟨ft,fun i hi ne => et i hi (cover i hi (Or.inl ne))⟩
      have W := match' u (t:=t) ⟨ft,fun i hi ne => et i hi (cover i hi (Or.inr ne))⟩
      have S := match' (v+u) (t:=t) ⟨ft,fun i hi ne => et i hi (cover i hi (by
        by_contra! none
        have ez : coeff N (v+u) ⟨i,hi⟩ = 0 := by
          rw [coeff_add,show coeff N v ⟨i,hi⟩ = 0 from Subtype.ext none.1,show coeff N u ⟨i,hi⟩ = 0 from Subtype.ext none.2,add_zero]
        exact ne (congrArg Subtype.val ez)))⟩
      exact S.trans ((ft.map_add _ hx _ hy).trans (congrArg₂ (h.bin (X 2)) V.symm W.symm))
    · intro a ha x hx
      let b : N.Element := ⟨a,ha⟩
      let v : Vector N I := ⟨x,hx⟩
      have ft := chosen v
      have E := match' (b • v) (t:=pick v.1) ⟨ft.1,fun i hi ne => ft.2 i hi (by
        intro eqn
        have z : coeff N (b • v) ⟨i,hi⟩ = 0 := by rw [coeff_smul,show coeff N v ⟨i,hi⟩ = 0 from Subtype.ext eqn,mul_zero]
        exact ne (congrArg Subtype.val z))⟩
      exact E.trans ((ft.1.map_smul _ ha _ hx).trans (congrArg (h.bin (X 3) a) (val v).symm))
  have basis' (i : M) (hi : r i I) : h.value g (basis N I i) = h.value f i := by
    let w := basisVector N (⟨i,hi⟩ : Point (r:=r) I)
    obtain ⟨s,hs,si⟩ := singleton_word N.naturals hi
    obtain ⟨t,ft,et⟩ := partial_lift N A ff hs
    have m := match' w (t:=t) ⟨ft,fun j hj nz => et j hj (by
      by_cases e : i=j
      · exact e ▸ si
      · exact (nz (by change h.value (basis N I i) j = N.zero; rw [basis_val N hj,if_neg e])).elim)⟩
    exact m.trans (et i hi si)
  exact ⟨g,⟨lin,basis'⟩,fun t ht => h.function_ext ht.1.func lin.func (fun x hx => linear_eq_of_support N A ht.1 lin ⟨x,hx⟩
    (fun i _ => (ht.2 _ i.2).trans (basis' _ i.2).symm))⟩

end
end Cotorsion.GBC.InternalModule.FreeModule
