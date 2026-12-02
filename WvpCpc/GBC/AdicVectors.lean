import WvpCpc.GBC.AdicAdjoin
import WvpCpc.GBC.CodedLinearMaps
import WvpCpc.GBC.IntegerLinearity

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def coefficients : Coefficients h where
  naturals := N
  fields := fields N
  axioms := ring N
  comm := fun {a b} ha hb => congrArg Subtype.val (mul_comm (⟨a,ha⟩ : Pad N) (⟨b,hb⟩ : Pad N))

def coefficientEquiv : Pad N ≃+* (coefficients N).Element where
  toFun a := ⟨a.1,a.2⟩
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev Vector (I : M) := FreeModule.Vector (coefficients N) I
def coordinate {I : M} (v : Vector N I) (i : FreeModule.Point (r:=r) I) : Pad N :=
  (coefficientEquiv N).symm (FreeModule.coeff (coefficients N) v i)

def scale {I : M} (s : Pad N) (v : Vector N I) : Vector N I := (coefficientEquiv N s) • v

@[simp] theorem coord_scale {I : M} (s : Pad N) (v : Vector N I) (i : FreeModule.Point (r:=r) I) :
    coordinate N (scale N s v) i=s*coordinate N v i := by simp [scale,coordinate]

@[simp] theorem coord_add {I : M} (v w : Vector N I) (i : FreeModule.Point (r:=r) I) :
    coordinate N (v+w) i=coordinate N v i+coordinate N w i := by simp [coordinate]

@[simp] theorem coord_zero {I : M} (i : FreeModule.Point (r:=r) I) : coordinate N 0 i=0 := by simp [coordinate]

@[simp] theorem coord_neg {I : M} (v : Vector N I) (i : FreeModule.Point (r:=r) I) :
    coordinate N (-v) i= -coordinate N v i := by simp [coordinate]

@[simp] theorem coord_sub {I : M} (v w : Vector N I) (i : FreeModule.Point (r:=r) I) :
    coordinate N (v-w) i=coordinate N v i-coordinate N w i := by simp only [sub_eq_add_neg,coord_add,coord_neg]

theorem vector_ext {I : M} {v w : Vector N I} (same : ∀ i, coordinate N v i=coordinate N w i) : v=w :=
  FreeModule.ext (coefficients N) _ _ (fun i => (coefficientEquiv N).symm.injective (same i))

@[simp] theorem scale_one {I : M} (v : Vector N I) : scale N 1 v=v := by
  apply vector_ext N; intro i; simp

@[simp] theorem scale_zero {I : M} (a : Pad N) : scale N a (0 : Vector N I)=0 := by
  apply vector_ext N; intro i; simp

theorem scale_add {I : M} (s : Pad N) (v w : Vector N I) : scale N s (v+w)=scale N s v+scale N s w := by
  apply vector_ext N; intro i
  rw [coord_scale,coord_add N v w,coord_add,coord_scale,coord_scale,mul_add]

theorem scale_scale {I : M} (s t : Pad N) (v : Vector N I) : scale N s (scale N t v)=scale N (s*t) v := by
  apply vector_ext N; intro i; simp only [coord_scale,mul_assoc]

theorem vector_separated {I : M} (v : Vector N I) (div : ∀ n : N.Element, ∃ w : Vector N I, v=scale N (integerHom N (power N n)) w) : v=0 := by
  apply vector_ext N; intro i
  rw [coord_zero]
  apply separated N
  intro n
  obtain ⟨w,eq⟩ := div n
  exact ⟨coordinate N w i,by rw [eq,coord_scale]⟩

def integerScalarMap := h.table
  (fun p => h.relationClass (sequences N) (relation N) (h.table h.first h.classMap_first (h.second p) N.set))
  (h.classMap_relationClass (h.classMap_const _) (h.classMap_const _)
    (Model.ClassMap.table_params h h.classMap_first h.classMap_second (h.classMap_const N.set))) h.emptySet (carrier N)

theorem integerScalarMap_val (a : Element N) : h.value (integerScalarMap N) a.1=(integerHom N a).1 := by
  unfold integerScalarMap
  rw [h.table_val _ _ _ _ (show r a.1 (carrier N) from a.2),h.second_pair]
  rfl

theorem integerScalarMap_function : IsFunction r (carrier N) (completion N) (integerScalarMap N) := by
  obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_relationClass (h.classMap_const (sequences N)) (h.classMap_const (relation N))
    (Model.ClassMap.table_params h h.classMap_first h.classMap_second (h.classMap_const N.set))) h.emptySet (carrier N)
  apply h.IsFunction_of_values ff
  intro a ha
  exact (integerScalarMap_val N ⟨a,ha⟩).symm ▸ (integerHom N (⟨a,ha⟩ : Element N)).2

def vectorFields (I : M) : Fields M :=
  let V := FreeModule.fields (coefficients N) I
  ![V 0,V 1,V 2,h.compose (integerScalarMap N) (V 3)]

theorem vectorFields_smul {I : M} (a : Element N) (v : Vector N I) :
    h.bin (vectorFields N I 3) a.1 v.1=(scale N (integerHom N a) v).1 := by
  change h.value (h.value (h.compose (integerScalarMap N) (FreeModule.smul (coefficients N) I)) a.1) v.1=_
  rw [h.compose_value (integerScalarMap_function N) a.2,integerScalarMap_val]
  rfl

theorem vectorModule (I : M) : RightModule h (InternalInteger.fields N) (vectorFields N I) := by
  let V := Vector N I
  let P := FreeModule.module (coefficients N) I
  have smul := vectorFields_smul N (I:=I)
  have one (v : V) : scale N (integerHom N 1) v=v := by apply vector_ext N; intro i; simp
  refine ⟨P.toAdditive,h.compose_function (integerScalarMap_function N) P.smul_func,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (smul 1 ⟨x,hx⟩).trans (congrArg Subtype.val (one ⟨x,hx⟩))
  · intro a ha b hb x hx
    let A : Element N := ⟨a,ha⟩
    let B : Element N := ⟨b,hb⟩
    let v : V := ⟨x,hx⟩
    have eq : scale N (integerHom N (B*A)) v=scale N (integerHom N A) (scale N (integerHom N B) v) := by
      apply vector_ext N; intro i; simp only [coord_scale,map_mul]; ring
    exact (smul (B*A) v).trans ((congrArg Subtype.val eq).trans
      ((smul A _).symm.trans (congrArg (h.bin (vectorFields N I 3) a) (smul B v).symm)))
  · intro a ha x hx y hy
    let A : Element N := ⟨a,ha⟩
    let v : V := ⟨x,hx⟩
    let w : V := ⟨y,hy⟩
    have eq : scale N (integerHom N A) (v+w)=scale N (integerHom N A) v+scale N (integerHom N A) w := by
      apply vector_ext N; intro i
      rw [coord_scale,coord_add N v w,coord_add,coord_scale,coord_scale,mul_add]
    exact (smul A (v+w)).trans ((congrArg Subtype.val eq).trans (congrArg₂ (h.bin (vectorFields N I 2)) (smul A v).symm (smul A w).symm))
  · intro a ha
    let A : Element N := ⟨a,ha⟩
    have eq : scale N (integerHom N A) (0 : V)=0 := by apply vector_ext N; intro i; simp
    exact (smul A 0).trans (congrArg Subtype.val eq)
  · intro a ha b hb x hx
    let A : Element N := ⟨a,ha⟩
    let B : Element N := ⟨b,hb⟩
    let v : V := ⟨x,hx⟩
    have eq : scale N (integerHom N (A+B)) v=scale N (integerHom N A) v+scale N (integerHom N B) v := by
      apply vector_ext N; intro i; simp [add_mul]
    exact (smul (A+B) v).trans ((congrArg Subtype.val eq).trans (congrArg₂ (h.bin (vectorFields N I 2)) (smul A v).symm (smul B v).symm))
  · intro x hx
    let v : V := ⟨x,hx⟩
    have eq : scale N (integerHom N 0) v=0 := by apply vector_ext N; intro i; simp
    exact (smul 0 v).trans (congrArg Subtype.val eq)

end
end Cotorsion.GBC.InternalPadic
