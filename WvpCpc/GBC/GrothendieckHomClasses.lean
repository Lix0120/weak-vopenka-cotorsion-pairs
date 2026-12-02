import WvpCpc.GBC.GrothendieckHom

namespace Cotorsion.GBC.PreadditiveCoding
open CategoryTheory InternalModule InternalModule.CoherentEnd
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D : Type v} [Category.{w} D] [Preadditive D] (C : PreadditiveCoding h D)
noncomputable section

theorem addTable_class {x y : M → M} (cx : h.ClassMap x) (cy : h.ClassMap y) : h.ClassMap (fun p=>C.addTable (x p) (y p)) := by
  apply Complex.operation_class _ (C.homSet_class cx cy) (C.homSet_class cx cy)
  let p := h.classMap_first.comp h h.classMap_first
  simpa only [h.first_pair,h.second_pair,Function.comp_def] using C.add_class (p.comp h cx) (p.comp h cy) (h.classMap_first.comp h h.classMap_second) h.classMap_second

theorem compTable_class {x y z : M → M} (cx : h.ClassMap x) (cy : h.ClassMap y) (cz : h.ClassMap z) :
    h.ClassMap (fun p=>C.compTable (x p) (y p) (z p)) := by
  apply Complex.operation_class _ (C.homSet_class cx cy) (C.homSet_class cy cz)
  let p := h.classMap_first.comp h h.classMap_first
  simpa only [h.first_pair,h.second_pair,Function.comp_def] using C.comp_class (p.comp h cx) (p.comp h cy) (p.comp h cz) (h.classMap_first.comp h h.classMap_second) h.classMap_second

theorem homModule_class {u x : M → M} (cu : h.ClassMap u) (cx : h.ClassMap x) : h.ClassMap (fun p=>code h (C.homModule (u p) (x p))) := by
  apply Complex.moduleCode_class
  intro i
  fin_cases i
  · exact C.homSet_class cu cx
  · exact C.zero_class cu cx
  · exact C.addTable_class cu cx
  · exact C.compTable_class cu cu cx

open private Cotorsion.GBC.InternalModule.CoherentEnd.function_class from WvpCpc.GBC.CoherentEndClasses
open private Cotorsion.GBC.PreadditiveCoding.post_class from WvpCpc.GBC.GrothendieckHom

theorem postCode_class {u x y g : M → M} (cu : h.ClassMap u) (cx : h.ClassMap x) (cy : h.ClassMap y) (cg : h.ClassMap g) :
    h.ClassMap (fun p=>C.post (u p) (x p) (y p) (g p)) := by
  have val := C.comp_class (h.classMap_first.comp h cu) (h.classMap_first.comp h cx) (h.classMap_first.comp h cy) h.classMap_second (h.classMap_first.comp h cg)
  apply Cotorsion.GBC.InternalModule.CoherentEnd.function_class (C.homSet_class cu cx) val
  · intro p
    obtain ⟨W,F,_⟩ := h.table_function (Cotorsion.GBC.PreadditiveCoding.post_class C (u p) (x p) (y p) (g p)) h.emptySet (C.homSet (u p) (x p))
    exact ⟨_,F⟩
  · intro p a ma
    apply (h.table_val _ _ _ _ ma).trans
    simp only [h.first_pair,h.second_pair,Function.comp_def]

end
end Cotorsion.GBC.PreadditiveCoding
