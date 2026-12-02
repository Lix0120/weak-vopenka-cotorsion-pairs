import WvpCpc.GBC.CoherentEndWeights

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InternalInteger FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) {I : M}
local notation "K" => Coefficients.integer N

theorem weighted_add {V z a f g k w : M} (A : Additive h V z a) (ff : IsFunction r I V f) (fg : IsFunction r I V g)
    (fk : IsFunction r I V k) (eqn : ∀ i, r i I → h.value k i=h.bin a (h.value f i) (h.value g i)) (mw : r w (coefficients K I)) :
    weighted N A I k w=h.bin a (weighted N A I f w) (weighted N A I g w) := by
  let B := A.integerModule_axioms N
  obtain ⟨F,fv⟩ := lift_spec K B ff
  obtain ⟨G,gv⟩ := lift_spec K B fg
  obtain ⟨T,tv⟩ := lift_spec K B fk
  have S := sumMap_linear (FreeModule.module K I) B F G
  apply (linear_eq_of_support K B T S ⟨w,mw⟩ (fun i _ => ?_)).trans (sumMap_value a mw)
  exact (tv i.1 i.2).trans ((eqn i.1 i.2).trans ((congrArg₂ (h.bin a) (fv i.1 i.2).symm (gv i.1 i.2).symm).trans (sumMap_value a (basisVector K i).2).symm))

theorem weighted_map {U u a V v b f k g w : M} (A : Additive h U u a) (B : Additive h V v b)
    (ff : IsFunction r I U f) (fk : IsFunction r I V k) (fg : IsFunction r U V g)
    (add : ∀ x, r x U → ∀ y, r y U → h.value g (h.bin a x y)=h.bin b (h.value g x) (h.value g y))
    (eqn : ∀ i, r i I → h.value k i=h.value g (h.value f i)) (mw : r w (coefficients K I)) :
    weighted N B I k w=h.value g (weighted N A I f w) := by
  let source := A.integerModule_axioms N
  let target := B.integerModule_axioms N
  obtain ⟨F,fv⟩ := lift_spec K source ff
  obtain ⟨T,tv⟩ := lift_spec K target fk
  have G := (linear_iff_additive N source target).2 ⟨fg,add⟩
  have C := Linear.compose h (FreeModule.module K I) F G
  apply (linear_eq_of_support K target T C ⟨w,mw⟩ (fun i _ => ?_)).trans (h.compose_value F.func mw)
  exact (tv i.1 i.2).trans ((eqn i.1 i.2).trans ((congrArg (h.value g) (fv i.1 i.2).symm).trans (h.compose_value F.func (basisVector K i).2).symm))

theorem weighted_basis {U z a f i : M} (A : Additive h U z a) (ff : IsFunction r I U f) (mi : r i I) :
    weighted N A I f (basis K I i)=h.value f i := (lift_spec K (A.integerModule_axioms N) ff).2 i mi

variable {R : RingFields M} {U X Y : Fields M}
def familyValues (I f v : M) := h.table _ ((h.classMap_const f).apply h h.classMap_second |>.apply h (h.classMap_first.apply h h.classMap_second)) v I

theorem familyValues_class (I f : M) : h.ClassMap (familyValues (h:=h) I f) :=
  (((h.classMap_const f).apply h h.classMap_second).apply h (h.classMap_first.apply h h.classMap_second)).table h (h.classMap_const _)

theorem familyValues_value {f v i : M} (mi : r i I) : h.value (familyValues (h:=h) I f v) i=h.bin f i (h.value v i) := by
  simp only [familyValues,h.table_val _ _ _ _ mi,h.first_pair,h.second_pair,Model.bin]

theorem familyValues_func {f v : M} (ff : ∀ i, r i I → Linear h (R 0) U X (h.value f i)) (fv : IsFunction r I (U 0) v) :
    IsFunction r I (X 0) (familyValues (h:=h) I f v) := by
  obtain ⟨_,fn,_⟩ := h.table_function (((h.classMap_const f).apply h h.classMap_second).apply h (h.classMap_first.apply h h.classMap_second)) v I
  exact h.IsFunction_of_values fn (fun i mi => (familyValues_value mi).symm ▸ h.value_mem (ff i mi).func (h.value_mem fv mi))

def liftValue (B : RightModule h R X) (I f v : M) (U : Fields M) :=
  weighted N B.toAdditive I (familyValues (h:=h) I f v) (weights N I (U 1) v)
theorem liftValue_class (B : RightModule h R X) (I f : M) (U : Fields M) :
    h.ClassMap (fun v => liftValue N B I f v U) :=
  weighted_class N B.toAdditive I (familyValues_class I f) (weights_class N I (U 1))

theorem liftValue_weight (A : RightModule h R U) (B : RightModule h R X) {f v w : M}
    (ff : ∀ i, r i I → Linear h (R 0) U X (h.value f i)) (mv : r v (carrier N I U)) (mw : r w (coefficients K I)) (cv : Covers N I (U 1) v w) :
    liftValue N B I f v U=weighted N B.toAdditive I (familyValues (h:=h) I f v) w := by
  apply weighted_independent N B.toAdditive (familyValues_func ff (func N mv)) (weights_mem N mv) mw
  intro i mi ne
  have nz : h.value v i≠U 1 := fun e => ne ((familyValues_value mi).trans ((congrArg (h.value (h.value f i)) e).trans ((ff i mi).map_zero h A B)))
  exact (weights_cover N i mi nz).trans (cv i mi nz).symm

def liftMap (B : RightModule h R X) (I f : M) (U : Fields M) :=
  h.table _ (h.classMap_second.comp h (liftValue_class N B I f U)) h.emptySet (carrier N I U)
theorem liftMap_value (B : RightModule h R X) {f v : M} (mv : r v (carrier N I U)) :
    h.value (liftMap N B I f U) v=liftValue N B I f v U := by
  simp only [liftMap,h.table_val _ _ _ _ mv,Function.comp_apply,h.second_pair]

theorem liftMap_func (B : RightModule h R X) {f : M} (ff : ∀ i, r i I → Linear h (R 0) U X (h.value f i)) :
    IsFunction r (carrier N I U) (X 0) (liftMap N B I f U) := by
  obtain ⟨_,ft,_⟩ := h.table_function (h.classMap_second.comp h (liftValue_class N B I f U)) h.emptySet (carrier N I U)
  exact h.IsFunction_of_values ft (fun v mv => (liftMap_value N B mv).symm ▸ weighted_mem N B.toAdditive (familyValues_func ff (func N mv)) (weights_mem N mv))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
