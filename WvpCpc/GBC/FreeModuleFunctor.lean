import WvpCpc.GBC.FreeModuleLift
import WvpCpc.GBC.ExtensionCodes

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

private def Extends (I : M) (X : Fields M) (f g : M) := Linear h (N.carrier) (fields N I) X g ∧
  ∀ i, r i I → h.value g (basis N I i) = h.value f i
private def allLifts := {p | Extends N (h.first (h.first p)) (readFields h (h.first (h.second (h.first p)))) (h.second (h.second (h.first p))) (h.second p)}

private theorem allLifts_mem : allLifts N ∈ classes := by
  let I := h.first ∘ h.first
  let X := h.first ∘ h.second ∘ h.first
  let f := h.second ∘ h.second ∘ h.first
  have cI : h.ClassMap I := h.classMap_first.comp h h.classMap_first
  have cX : h.ClassMap X := (h.classMap_first.comp h h.classMap_second).comp h h.classMap_first
  have cf : h.ClassMap f := (h.classMap_first.comp h h.classMap_second).comp h h.classMap_second
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := (AlgebraFormula.linear.call [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9]).conj
    (.allIn 14 (v 10) (.eq (.app (v 9) (.app (v 11) (v 14))) (.app (v 12) (v 14))))
  let fs : Fin 13 → M → M := ![fun _ => N.carrier,coefficients N ∘ I,zero N ∘ I,add N ∘ I,smul N ∘ I,
    fun p => readFields h (X p) 0,fun p => readFields h (X p) 1,fun p => readFields h (X p) 2,fun p => readFields h (X p) 3,h.second,I,basisTable N ∘ I,f]
  have cf' : ∀ k, h.ClassMap (fs k) := by
    intro k
    fin_cases k
    · exact h.classMap_const _
    · exact cI.comp h (carrier_class N.naturals _)
    · exact cI.comp h (zero_class N)
    · exact cI.comp h (add_class N)
    · exact cI.comp h (smul_class N)
    · exact cX.comp h (readFields_class h 0)
    · exact cX.comp h (readFields_class h 1)
    · exact cX.comp h (readFields_class h 2)
    · exact cX.comp h (readFields_class h 3)
    · exact h.classMap_second
    · exact cI
    · exact cI.comp h (basisTable_class N)
    · exact cf
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs cf'
  convert c using 1
  ext p
  simp only [Set.mem_setOf_eq,φ,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,interpret_linear,SetTerm.interpret,Function.update,v]
  let Y := readFields h (X p)
  have eta : ![Y 0,Y 1,Y 2,Y 3] = Y := by funext k; fin_cases k <;> rfl
  change Extends N (I p) Y (f p) (h.second p) ↔ Linear h _ (fields N (I p)) ![Y 0,Y 1,Y 2,Y 3] (h.second p) ∧
    ∀ i, r i (I p) → h.value (h.second p) (h.value (basisTable N (I p)) i) = h.value (f p) i
  rw [eta]
  apply and_congr_right
  intro _
  constructor <;> intro ev i hi <;> simpa [basisTable_val N hi] using ev i hi

private def choice := (h.choiceMap (allLifts_mem N)).choose
private theorem choice_class : h.ClassMap (choice N) := (h.choiceMap (allLifts_mem N)).choose_spec.1

/-- The admissible class function giving the linear extension from the free module. -/
def lift (I : M) (X : Fields M) (f : M) := choice N (h.opair I (h.opair (code h X) f))

theorem lift_class {I f : M → M} {X : M → Fields M} (cI : h.ClassMap I) (cX : ∀ k, h.ClassMap (fun p => X p k)) (cf : h.ClassMap f) :
    h.ClassMap (fun p => lift N (I p) (X p) (f p)) :=
  (cI.pair h ((((cX 0).pair h (cX 1)).pair h ((cX 2).pair h (cX 3))).pair h cf)).comp h (choice_class N)

theorem lift_spec {I f : M} {X : Fields M} (A : RightModule h (N.fields) X) (ff : IsFunction r I (X 0) f) :
    Linear h (N.carrier) (fields N I) X (lift N I X f) ∧
    ∀ i, r i I → h.value (lift N I X f) (basis N I i) = h.value f i := by
  have rel (g : M) : Rel r (allLifts N) (h.opair I (h.opair (code h X) f)) g ↔ Extends N I X f g := by simp [h.rel_iff,allLifts]
  obtain ⟨g,G⟩ := (existsUnique_lift N A ff).exists
  exact (rel _).1 ((h.choiceMap (allLifts_mem N)).choose_spec.2 _ ⟨g,(rel g).2 G⟩)

/-- The homomorphism on free modules induced by an internal function I → J. -/
def map (I J f : M) := lift N I (fields N J) (h.compose f (basisTable N J))

theorem map_class {I J f : M → M} (cI : h.ClassMap I) (cJ : h.ClassMap J) (cf : h.ClassMap f) :
    h.ClassMap (fun p => map N (I p) (J p) (f p)) :=
  lift_class N cI (fun k => cJ.comp h (fields_class N k)) (h.classMap_compose cf (cJ.comp h (basisTable_class N)))

theorem map_linear {I J f : M} (F : IsFunction r I J f) : Linear h (N.carrier) (fields N I) (fields N J) (map N I J f) :=
  (lift_spec N (module N J) (h.compose_function F (basisTable_function N J))).1

theorem map_basis {I J f i : M} (F : IsFunction r I J f) (hi : r i I) : h.value (map N I J f) (basis N I i) = basis N J (h.value f i) :=
  ((lift_spec N (module N J) (h.compose_function F (basisTable_function N J))).2 i hi).trans
    ((h.compose_value F hi).trans (basisTable_val N (h.value_mem F hi)))

theorem map_identity (I : M) : map N I I (h.identity I) = h.identity (coefficients N I) := by
  apply h.function_ext (map_linear N (h.identity_function I)).func (h.identity_function _)
  intro v hv
  apply linear_eq_of_support N (module N I) (map_linear N (h.identity_function I)) (Linear.identity h _ (module N I)) ⟨v,hv⟩
  intro i _
  exact (map_basis N (h.identity_function I) i.2).trans ((congrArg (basis N I) (h.identity_value i.2)).trans (h.identity_value (basis_mem N i.2)).symm)

theorem map_comp {I J K f g : M} (F : IsFunction r I J f) (G : IsFunction r J K g) :
    h.compose (map N I J f) (map N J K g) = map N I K (h.compose f g) := by
  have u := map_linear N F
  have v := map_linear N G
  have uv := Linear.compose h (module N I) u v
  have w := map_linear N (h.compose_function F G)
  apply h.function_ext uv.func w.func
  intro x hx
  apply linear_eq_of_support N (module N K) uv w ⟨x,hx⟩
  intro i _
  change h.value (h.compose _ _) (basis N I i.1) = _
  rw [h.compose_value u.func (basis_mem N i.2),map_basis N F i.2,map_basis N G (h.value_mem F i.2)]
  exact ((map_basis N (h.compose_function F G) i.2).trans (congrArg (basis N K) (h.compose_value F i.2))).symm

end
end Cotorsion.GBC.InternalModule.FreeModule
