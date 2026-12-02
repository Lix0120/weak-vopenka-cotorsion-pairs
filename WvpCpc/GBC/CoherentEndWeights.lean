import WvpCpc.GBC.CoherentEndCoordinates
import WvpCpc.GBC.IntegerMapValues

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InternalInteger FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I : M}
local notation "K" => Coefficients.integer N

private def support (I z v : M) :=
  h.classSection (h.class_neg ((h.classMap_first.apply h h.classMap_second).equalizer h (h.classMap_const z))) v I
private theorem support_class (I z : M) : h.ClassMap (support (h:=h) I z) :=
  h.classMap_classSection _ h.classMap_id (h.classMap_const _)
private theorem mem_support {z v i : M} : r i (support (h:=h) I z v) ↔ r i I ∧ h.value v i≠z := by
  simp only [support,h.mem_classSection,Set.mem_compl_iff,Set.mem_setOf_eq,h.first_pair,h.second_pair]

private def indicatorAt (p : M) := if r (h.second p) (h.first p) then (K).one else (K).zero
private theorem indicatorAt_class : h.ClassMap (indicatorAt N) := Model.ClassMap.ite h
  (h.classMap_second.membership h h.classMap_first) (h.classMap_const _) (h.classMap_const _)
def indicator (I S : M) := h.table _ (indicatorAt_class N) S I
theorem indicator_value {S i : M} (mi : r i I) : h.value (indicator N I S) i=if r i S then (K).one else (K).zero := by
  simp only [indicator,h.table_val _ _ _ _ mi,indicatorAt,h.first_pair,h.second_pair]
theorem indicator_mem {S w : M} (mw : r w (N.words I)) (cover : ∀ i, r i I → r i S → r i (h.range w)) :
    r (indicator N I S) (coefficients K I) := by
  obtain ⟨_,f,_⟩ := h.table_function (indicatorAt_class N) S I
  refine (FreeModule.mem_carrier N _).2 ⟨h.IsFunction_of_values f (fun i mi => ?_),w,mw,fun i mi ne => cover i mi ?_⟩
  · change r (h.value (indicator N I S) i) (K).carrier
    rw [indicator_value N mi]
    split <;> first | exact (K).axioms.one_mem | exact (K).axioms.zero_mem
  · by_contra bad
    exact ne ((indicator_value N mi).trans (if_neg bad))

def weights (I z v : M) := indicator N I (support (h:=h) I z v)
theorem weights_class (I z : M) : h.ClassMap (weights N I z) :=
  (support_class I z).comp h ((indicatorAt_class N).table h (h.classMap_const I))

def Covers (I z v w : M) := ∀ i, r i I → h.value v i≠z → h.value w i=(K).one

theorem weights_cover {z v : M} : Covers N I z v (weights N I z v) :=
  fun _ mi nz => (indicator_value N mi).trans (if_pos (mem_support.2 ⟨mi,nz⟩))

theorem weights_mem {U : Fields M} {v : M} (mv : r v (carrier N I U)) : r (weights N I (U 1) v) (coefficients K I) := by
  obtain ⟨_,w,mw,cover⟩ := (mem_carrier N I U).1 mv
  exact indicator_mem N mw (fun i mi m => cover i mi (mem_support.1 m).2)

theorem common_weights {U : Fields M} {v w : M} (mv : r v (carrier N I U)) (mw : r w (carrier N I U)) :
    ∃ q, r q (coefficients K I) ∧ Covers N I (U 1) v q ∧ Covers N I (U 1) w q := by
  obtain ⟨s,ms,cov⟩ := FreeModule.common_support N (R:=![U 0,U 1,U 1,U 2,U 3]) mv mw
  exact ⟨_,indicator_mem N ms (S:=h.range s) (fun _ _ m=>m),fun i mi ne => (indicator_value N mi).trans (if_pos (cov i mi (.inl ne))),
    fun i mi ne => (indicator_value N mi).trans (if_pos (cov i mi (.inr ne)))⟩

variable {V z a : M} (A : Additive h V z a)

def weighted (I f w : M) := h.value (lift K I (A.integerModule N) f) w

theorem weighted_class (I : M) {f w : M → M} (cf : h.ClassMap f) (cw : h.ClassMap w) :
    h.ClassMap (fun x => weighted N A I (f x) (w x)) :=
  (lift_class K (X:=fun _ => A.integerModule N) (h.classMap_const I) (fun _ => h.classMap_const _) cf).apply h cw

theorem weighted_mem {f w : M} (ff : IsFunction r I V f) (mw : r w (coefficients K I)) : r (weighted N A I f w) V :=
  h.value_mem (lift_spec K (A.integerModule_axioms N) ff).1.func mw

theorem weighted_independent {f w t : M} (ff : IsFunction r I V f) (mw : r w (coefficients K I)) (mt : r t (coefficients K I))
    (eqn : ∀ i, r i I → h.value f i≠z → h.value w i=h.value t i) : weighted N A I f w=weighted N A I f t := by
  let B := A.integerModule_axioms N
  obtain ⟨F,ev⟩ := lift_spec K B ff
  let L : Vector K I →+ A.Element := AddMonoidHom.mk' (fun v => ⟨_,h.value_mem F.func v.2⟩)
    (fun x y => Subtype.ext (F.map_add _ x.2 _ y.2))
  let W : Vector K I := ⟨w,mw⟩
  let T : Vector K I := ⟨t,mt⟩
  have same := linear_eq_of_support K B F (zero_linear h (FreeModule.module K I) B) (W-T) (fun i nz => by
    apply (ev i.1 i.2).trans
    apply Eq.trans _ (constantMap_value h _ (basisVector K i).2).symm
    change h.value f i.1=z
    by_contra ne
    apply nz
    change coeff K (W + -T) i=0
    rw [coeff_add,coeff_neg,show coeff K W i=coeff K T i from Subtype.ext (eqn i.1 i.2 ne),add_neg_cancel])
  have zer : L (W-T)=0 := Subtype.ext (same.trans (constantMap_value h _ (W-T).2))
  have eq : L W=L T := sub_eq_zero.mp ((L.map_sub W T).symm.trans zer)
  exact congrArg Subtype.val eq

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
