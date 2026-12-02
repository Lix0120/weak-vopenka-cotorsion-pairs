import WvpCpc.GBC.FreeCoefficients
import WvpCpc.GBC.BinaryTables
import WvpCpc.GBC.Coefficients

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

abbrev coefficients := carrier N.naturals (N.fields)
abbrev Vector (I : M) := {v : M // r v (coefficients N I)}
abbrev Point (I : M) := {i : M // r i I}
def coeff {I : M} (v : Vector N I) (i : Point (r:=r) I) : N.Element :=
  ⟨_,h.value_mem (isFunction N.naturals _ v.2) i.2⟩

theorem ext {I : M} (v w : Vector N I) (e : ∀ i, coeff N v i = coeff N w i) : v = w :=
  Subtype.ext (h.function_ext (isFunction N.naturals _ v.2) (isFunction N.naturals _ w.2) (fun i hi => congrArg Subtype.val (e ⟨i,hi⟩)))

def zero (I : M) := constantMap h I (N.zero)
theorem zero_class : h.ClassMap (zero N) := (h.classMap_const (N.zero)).table_params h (h.classMap_const _) h.classMap_id

theorem zero_mem (I : M) : r (zero N I) (coefficients N I) := by
  obtain ⟨w,hw⟩ := empty_word N.naturals I
  have ev (x : M) (hx : r x I) : h.value (zero N I) x = N.zero := constantMap_value h _ hx
  obtain ⟨_,hf,_⟩ := h.table_function (h.classMap_const (N.zero)) h.emptySet I
  exact (mem_carrier N.naturals _).2 ⟨h.IsFunction_of_values hf (fun i hi => ev i hi ▸ (N.axioms).zero_mem),w,hw,
    fun i hi ne => (ne (ev i hi)).elim⟩

private def pointwise {f : M → M} (cf : h.ClassMap f) (p : M) := h.table f cf (h.opair (h.second (h.first p)) (h.second p)) (h.first (h.first p))
private theorem pointwise_class {f : M → M} (cf : h.ClassMap f) : h.ClassMap (pointwise cf) :=
  cf.table_params h ((h.classMap_first.comp h h.classMap_second).pair h h.classMap_second) (h.classMap_first.comp h h.classMap_first)
private theorem pointwise_func {I x y Z : M} {f : M → M} (cf : h.ClassMap f)
    (mem : ∀ i, r i I → r (f (h.opair (h.opair x y) i)) Z) : IsFunction r I Z (pointwise cf (h.opair (h.opair I x) y)) := by
  obtain ⟨_,F,ev⟩ := h.table_function cf (h.opair x y) I
  simpa [pointwise] using h.IsFunction_of_values F (fun i hi => ev i hi ▸ mem i hi)

private theorem pointwise_val {I x y i : M} {f : M → M} (cf : h.ClassMap f) (hi : r i I) :
    h.value (pointwise cf (h.opair (h.opair I x) y)) i = f (h.opair (h.opair x y) i) := by simp [pointwise,h.table_val _ _ _ _ hi]

private def plusAt (p : M) := h.bin (N.add) (h.value (h.first (h.first p)) (h.second p)) (h.value (h.second (h.first p)) (h.second p))
private theorem plusAt_class : h.ClassMap (plusAt N) :=
  ((h.classMap_const _).apply h ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second)).apply h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)

private def scalarAt (p : M) := h.bin (N.mul) (h.first (h.first p)) (h.value (h.second (h.first p)) (h.second p))
private theorem scalarAt_class : h.ClassMap (scalarAt N) :=
  ((h.classMap_const _).apply h (h.classMap_first.comp h h.classMap_first)).apply h ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)

def add (I : M) := h.binaryTable (pointwise_class (plusAt_class N)) (X:=coefficients N) (carrier_class N.naturals (N.fields)) I
def smul (I : M) := h.binaryTable (pointwise_class (scalarAt_class N)) (X:=fun _ => N.carrier) (carrier_class N.naturals (N.fields)) I

theorem add_class : h.ClassMap (add N) := h.classMap_binaryTable _ (carrier_class N.naturals (N.fields)) (carrier_class N.naturals (N.fields))
theorem smul_class : h.ClassMap (smul N) := h.classMap_binaryTable _ (h.classMap_const _) (carrier_class N.naturals (N.fields))

private theorem add_mem_raw {I v w : M} (hv : r v (coefficients N I)) (hw : r w (coefficients N I)) :
    r (pointwise (plusAt_class N) (h.opair (h.opair I v) w)) (coefficients N I) := by
  let V : Vector N I := ⟨v,hv⟩
  let W : Vector N I := ⟨w,hw⟩
  have ev (i : Point (r:=r) I) : plusAt N (h.opair (h.opair v w) i.1) = (coeff N V i + coeff N W i).1 := by simp [plusAt]; rfl
  obtain ⟨d,hd,cover⟩ := common_support N.naturals _ hv hw
  refine (mem_carrier N.naturals _).2 ⟨pointwise_func _ (fun i hi => ev ⟨i,hi⟩ ▸ (coeff N V ⟨i,hi⟩ + coeff N W ⟨i,hi⟩).2),d,hd,fun i hi ne => cover i hi ?_⟩
  by_contra! e
  apply ne
  rw [pointwise_val _ hi,ev ⟨i,hi⟩]
  have z₁ : coeff N V ⟨i,hi⟩ = 0 := Subtype.ext e.1
  have z₂ : coeff N W ⟨i,hi⟩ = 0 := Subtype.ext e.2
  rw [z₁,z₂,add_zero]
  rfl

private theorem smul_mem_raw {I a v : M} (ha : r a (N.carrier)) (hv : r v (coefficients N I)) :
    r (pointwise (scalarAt_class N) (h.opair (h.opair I a) v)) (coefficients N I) := by
  let V : Vector N I := ⟨v,hv⟩
  let b : N.Element := ⟨a,ha⟩
  have ev (i : Point (r:=r) I) : scalarAt N (h.opair (h.opair a v) i.1) = (b * coeff N V i).1 := by simp [scalarAt]; rfl
  obtain ⟨_,d,hd,cover⟩ := (mem_carrier N.naturals _).1 hv
  refine (mem_carrier N.naturals _).2 ⟨pointwise_func _ (fun i hi => ev ⟨i,hi⟩ ▸ (b * coeff N V ⟨i,hi⟩).2),d,hd,fun i hi ne => cover i hi (fun e => ne ?_)⟩
  rw [pointwise_val _ hi,ev ⟨i,hi⟩]
  have Z : coeff N V ⟨i,hi⟩ = 0 := Subtype.ext e
  rw [Z,mul_zero]
  rfl

theorem add_function (I : M) : IsFunction r (coefficients N I) (h.functions (coefficients N I) (coefficients N I)) (add N I) :=
  h.binaryTable_function (X:=coefficients N) (Y:=coefficients N) (i:=I) _ _ (fun _ hv _ hw => add_mem_raw N hv hw)
theorem smul_function (I : M) : IsFunction r (N.carrier) (h.functions (coefficients N I) (coefficients N I)) (smul N I) :=
  h.binaryTable_function (X:=fun _ => N.carrier) (Y:=coefficients N) (i:=I) _ _ (fun _ ha _ hv => smul_mem_raw N ha hv)

instance {I : M} : Zero (Vector N I) := ⟨⟨_,zero_mem N I⟩⟩
instance {I : M} : Add (Vector N I) := ⟨fun v w => ⟨_,h.bin_mem (add_function N I) v.2 w.2⟩⟩
instance {I : M} : SMul (N.Element) (Vector N I) := ⟨fun a v => ⟨_,h.bin_mem (smul_function N I) a.2 v.2⟩⟩

@[simp] theorem coeff_zero {I : M} (i : Point (r:=r) I) : coeff N 0 i = 0 := Subtype.ext (constantMap_value h _ i.2)

@[simp] theorem coeff_add {I : M} (x y : Vector N I) (i : Point (r:=r) I) : coeff N (x+y) i = coeff N x i + coeff N y i := by
  apply Subtype.ext
  change h.value (h.bin (add N I) x.1 y.1) i.1 = _
  rw [add,h.binaryTable_val _ _ x.2 y.2,pointwise_val _ i.2]
  simp [plusAt]; rfl

@[simp] theorem coeff_smul {I : M} (a : N.Element) (x : Vector N I) (i : Point (r:=r) I) : coeff N (a • x) i = a * coeff N x i := by
  apply Subtype.ext
  change h.value (h.bin (smul N I) a.1 x.1) i.1 = _
  rw [smul,h.binaryTable_val (X:=fun _ => N.carrier) (i:=I) _ _ a.2 x.2,pointwise_val _ i.2]
  simp [scalarAt]; rfl

end
end Cotorsion.GBC.InternalModule.FreeModule
