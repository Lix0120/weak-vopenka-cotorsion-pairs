import WvpCpc.GBC.MaterialEvaluation
import WvpCpc.GBC.GraphArrowFamilies
import WvpCpc.GBC.BinaryTables

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

variable {op : M → M}
def operation (A B : M) (c : h.ClassMap op) := h.binaryTable
  (((h.classMap_first.comp h h.classMap_second).pair h h.classMap_second).comp h c) (X:=fun _ => A) (h.classMap_const B) h.emptySet

theorem operation_value {A B x y : M} (c : h.ClassMap op) (mx : r x A) (my : r y B) :
    h.bin (operation A B c) x y=op (h.opair x y) := by
  rw [operation,h.binaryTable_val (X:=fun _=>A) (Y:=fun _=>B) _ _ mx my]
  simp only [Function.comp_apply,h.first_pair,h.second_pair]

theorem operation_func {A B C : M} (c : h.ClassMap op) (mem : ∀ x, r x A → ∀ y, r y B → r (op (h.opair x y)) C) :
    IsFunction r A (h.functions B C) (operation A B c) := by
  apply h.binaryTable_function (X:=fun _=>A) (Y:=fun _=>B)
  intro x mx y my
  simpa only [Function.comp_apply,h.first_pair,h.second_pair] using mem x mx y my

private def plusValue (a : M) (p : M) := h.bin a (h.value (h.first (h.first p)) (h.second p)) (h.value (h.second (h.first p)) (h.second p))
private theorem plusValue_class (a : M) : h.ClassMap (plusValue (h:=h) a) :=
  ((h.classMap_const a).apply h ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second)).apply h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)

def sumMap (D a f g : M) := h.table _ (plusValue_class (h:=h) a) (h.opair f g) D
theorem sumMap_class (D a : M) {f g : M → M} (cf : h.ClassMap f) (cg : h.ClassMap g) :
    h.ClassMap (fun p => sumMap (h:=h) D a (f p) (g p)) :=
  (plusValue_class (h:=h) a).table_params h (cf.pair h cg) (h.classMap_const D)
theorem sumMap_value {D f g i : M} (a : M) (mi : r i D) :
    h.value (sumMap (h:=h) D a f g) i=h.bin a (h.value f i) (h.value g i) := by
  simp only [sumMap,h.table_val _ _ _ _ mi,plusValue,h.first_pair,h.second_pair]
theorem sumMap_func {D f g Y a : M} (fa : IsFunction r Y (h.functions Y Y) a)
    (ff : IsFunction r D Y f) (fg : IsFunction r D Y g) : IsFunction r D Y (sumMap (h:=h) D a f g) := by
  obtain ⟨_,fo,ev⟩ := h.table_function (plusValue_class (h:=h) a) (h.opair f g) D
  apply h.IsFunction_of_values fo
  intro i mi
  rw [ev i mi]
  simpa only [plusValue,h.first_pair,h.second_pair] using h.bin_mem fa (h.value_mem ff mi) (h.value_mem fg mi)

variable {R : RingFields M} {X Y : Fields M} (A : RightModule h R X) (B : RightModule h R Y)

include A B in
theorem sumMap_linear {f g : M} (F : Linear h (R 0) X Y f) (G : Linear h (R 0) X Y g) :
    Linear h (R 0) X Y (sumMap (h:=h) (X 0) (Y 2) f g) := by
  refine ⟨sumMap_func B.add_func F.func G.func,?_,?_⟩
  · intro x mx y my
    rw [sumMap_value _ (h.bin_mem A.add_func mx my),F.map_add _ mx _ my,G.map_add _ mx _ my,sumMap_value _ mx,sumMap_value _ my]
    let z (e : M) (me : r e (Y 0)) : B.toAdditive.Element := ⟨e,me⟩
    exact congrArg Subtype.val (add_add_add_comm (z _ (h.value_mem F.func mx)) (z _ (h.value_mem F.func my))
      (z _ (h.value_mem G.func mx)) (z _ (h.value_mem G.func my)))
  · intro s ms x mx
    rw [sumMap_value _ (h.bin_mem A.smul_func ms mx),F.map_smul _ ms _ mx,G.map_smul _ ms _ mx,sumMap_value _ mx,
      B.smul_add _ ms _ (h.value_mem F.func mx) _ (h.value_mem G.func mx)]

theorem negMap_linear : Linear h (R 0) Y Y B.toAdditive.negMap := by
  refine ⟨B.toAdditive.negMap_function,?_,?_⟩
  · intro x mx y my
    let a : B.toAdditive.Element := ⟨x,mx⟩
    let b : B.toAdditive.Element := ⟨y,my⟩
    exact congrArg Subtype.val (neg_add (a:=a) (b:=b))
  · intro s ms x mx
    let a : B.toAdditive.Element := ⟨x,mx⟩
    let L : B.toAdditive.Element →+ B.toAdditive.Element :=
      { toFun := fun b => ⟨h.bin (Y 3) s b.1,h.bin_mem B.smul_func ms b.2⟩
        map_zero' := Subtype.ext (B.smul_zero s ms)
        map_add' := fun b c => Subtype.ext (B.smul_add s ms _ b.2 _ c.2) }
    exact congrArg Subtype.val (L.map_neg a).symm

end
end Cotorsion.GBC.InternalModule.CoherentEnd
