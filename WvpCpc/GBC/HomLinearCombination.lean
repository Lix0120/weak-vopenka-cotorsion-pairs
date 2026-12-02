import WvpCpc.GBC.IntegerMapValues

namespace Cotorsion.GBC.InternalInteger
open InternalModule FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
local notation "K" => Coefficients.integer N
noncomputable section

namespace HomFamily
variable (h)

private def entry (g p : M) := h.bin g (h.second p) (h.first p)
private theorem entry_class (g : M) : h.ClassMap (entry h g) :=
  ((h.classMap_const g).apply h h.classMap_second).apply h h.classMap_first

def row (I g x : M) := h.table (entry h g) (entry_class h g) x I

theorem row_class (I g : M) : h.ClassMap (row h I g) := (entry_class h g).table h (h.classMap_const _)

theorem row_value {I g x i : M} (mi : r i I) : h.value (row h I g x) i=h.bin g i x := by
  rw [row,h.table_val _ _ _ _ mi]
  simp only [entry,h.first_pair,h.second_pair]

variable {h}
structure LinearFamily (I : M) (X Y : Fields M) (g : M) : Prop where
  linear : ∀ i, r i I → Linear h (carrier N) X Y (h.value g i)

variable {N} in
theorem LinearFamily.row_function {I g x : M} {X Y : Fields M} (F : LinearFamily N I X Y g) (mx : r x (X 0)) :
    IsFunction r I (Y 0) (row h I g x) := by
  obtain ⟨_,ff,_⟩ := h.table_function (entry_class h g) x I
  apply h.IsFunction_of_values ff
  intro i mi
  rw [show h.value (h.table (entry h g) (entry_class h g) x I) i=h.bin g i x from row_value h mi]
  exact h.value_mem (F.linear i mi).func mx

def evaluate (I : M) (Y : Fields M) (g x v : M) :=
  h.value (lift K I Y (row h I g x)) v

theorem evaluate_class {I g : M} {Y : Fields M} {x v : M → M} (cx : h.ClassMap x) (cv : h.ClassMap v) :
    h.ClassMap (fun t => evaluate N I Y g (x t) (v t)) :=
  (lift_class K (I:=fun _ => I) (X:=fun _ => Y) (f:=fun t => row h I g (x t)) (h.classMap_const I)
    (fun k => h.classMap_const (Y k)) (cx.comp h (row_class h I g))).apply h cv

variable {N}
theorem LinearFamily.values {I g x : M} {X Y : Fields M} (F : LinearFamily N I X Y g) (B : RightModule h (fields N) Y) (mx : r x (X 0)) :
    AdditiveValues (h:=h) (FreeModule.fields K I) Y (evaluate N I Y g x) :=
  AdditiveValues.of_linear (lift_spec K B (F.row_function mx)).1

theorem LinearFamily.evaluate_basis {I g x i : M} {X Y : Fields M} (F : LinearFamily N I X Y g) (B : RightModule h (fields N) Y)
    (mx : r x (X 0)) (mi : r i I) : evaluate N I Y g x (basis K I i)=h.bin g i x :=
  ((lift_spec K B (F.row_function mx)).2 i mi).trans (row_value h mi)

variable (N)
def combination (I : M) (X Y : Fields M) (g v : M) :=
  h.table _ (evaluate_class N (I:=I) (g:=g) (Y:=Y) h.classMap_second h.classMap_first) v (X 0)

theorem combination_class (I : M) (X Y : Fields M) (g : M) : h.ClassMap (combination N I X Y g) :=
  (evaluate_class N (I:=I) (g:=g) (Y:=Y) h.classMap_second h.classMap_first).table h (h.classMap_const _)

theorem combination_value {I g x v : M} {X Y : Fields M} (mx : r x (X 0)) :
    h.value (combination N I X Y g v) x=evaluate N I Y g x v := by
  rw [combination,h.table_val _ _ _ _ mx]
  simp only [h.first_pair,h.second_pair]

variable {N}
theorem LinearFamily.linear_combination {I g v : M} {X Y : Fields M} (F : LinearFamily N I X Y g)
    (A : RightModule h (fields N) X) (B : RightModule h (fields N) Y) (mv : r v (coefficients K I)) :
    Linear h (carrier N) X Y (combination N I X Y g v) := by
  obtain ⟨_,ff,_⟩ := h.table_function (evaluate_class N (I:=I) (g:=g) (Y:=Y) h.classMap_second h.classMap_first) v (X 0)
  apply (linear_iff_additive N A B).2
  refine ⟨h.IsFunction_of_values ff (fun x mx => (combination_value N mx).symm ▸ (F.values B mx).mem v mv),?_⟩
  intro x mx y my
  have ms := h.bin_mem A.add_func mx my
  rw [combination_value N ms,combination_value N mx,combination_value N my]
  apply (F.values B ms).ext_basis N B ((F.values B mx).sum N B (F.values B my)) _ mv
  intro i mi
  exact (F.evaluate_basis B ms mi).trans (((F.linear i mi).map_add x mx y my).trans
    (congrArg₂ (h.bin (Y 2)) (F.evaluate_basis B mx mi).symm (F.evaluate_basis B my mi).symm))

theorem LinearFamily.combination_basis {I g i : M} {X Y : Fields M} (F : LinearFamily N I X Y g)
    (A : RightModule h (fields N) X) (B : RightModule h (fields N) Y) (mi : r i I) :
    combination N I X Y g (basis K I i)=h.value g i := by
  apply h.function_ext (F.linear_combination A B (basisVector K ⟨i,mi⟩).2).func (F.linear i mi).func
  exact fun x mx => (combination_value N mx).trans (F.evaluate_basis B mx mi)

theorem LinearFamily.combination_add {I g v w x : M} {X Y : Fields M} (F : LinearFamily N I X Y g)
    (B : RightModule h (fields N) Y) (mv : r v (coefficients K I)) (mw : r w (coefficients K I)) (mx : r x (X 0)) :
    h.value (combination N I X Y g (h.bin (FreeModule.add K I) v w)) x =
      h.bin (Y 2) (h.value (combination N I X Y g v) x) (h.value (combination N I X Y g w) x) := by
  rw [combination_value N mx,combination_value N mx,combination_value N mx]
  exact (F.values B mx).add v mv w mw

end HomFamily
end
end Cotorsion.GBC.InternalInteger
