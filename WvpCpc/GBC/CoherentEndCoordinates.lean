import WvpCpc.GBC.CoherentEndSum

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I : M} {R : RingFields M} {U : Fields M}

private def entryAt (z p : M) := if h.first (h.first p)=h.second p then h.second (h.first p) else z
private theorem entryAt_class (z : M) : h.ClassMap (entryAt (h:=h) z) :=
  Model.ClassMap.ite h ((h.classMap_first.comp h h.classMap_first).equalizer h h.classMap_second)
    (h.classMap_first.comp h h.classMap_second) (h.classMap_const _)
def single (I z i x : M) := h.table _ (entryAt_class (h:=h) z) (h.opair i x) I
theorem single_class {I i x : M → M} (z : M) (cI : h.ClassMap I) (ci : h.ClassMap i) (cx : h.ClassMap x) :
    h.ClassMap (fun p => single (h:=h) (I p) z (i p) (x p)) := (entryAt_class (h:=h) z).table_params h (ci.pair h cx) cI
theorem single_value {i j x : M} (z : M) (mj : r j I) : h.value (single (h:=h) I z i x) j = if i=j then x else z := by
  simp only [single,h.table_val _ _ _ _ mj,entryAt,h.first_pair,h.second_pair]

theorem single_mem (A : RightModule h R U) {i x : M} (mi : r i I) (mx : r x (U 0)) : r (single (h:=h) I (U 1) i x) (carrier N I U) := by
  obtain ⟨w,mw,wi⟩ := FreeModule.singleton_word N mi
  obtain ⟨_,f,ev⟩ := h.table_function (entryAt_class (h:=h) (U 1)) (h.opair i x) I
  refine (mem_carrier N I U).2 ⟨h.IsFunction_of_values f (fun j mj => ?_),w,mw,fun j mj ne => ?_⟩
  · change r (h.value (single (h:=h) I (U 1) i x) j) (U 0)
    rw [single_value _ mj]
    split
    · exact mx
    · exact A.zero_mem
  · by_cases e : i=j
    · exact e ▸ wi
    · exact (ne ((single_value _ mj).trans (if_neg e))).elim

def inclusion (I : M) (U : Fields M) (i : M) := h.table _ (single_class (U 1) (h.classMap_const I) h.classMap_first h.classMap_second) i (U 0)
theorem inclusion_class (I : M) (U : Fields M) : h.ClassMap (inclusion (h:=h) I U) :=
  (single_class (U 1) (h.classMap_const I) h.classMap_first h.classMap_second).table h (h.classMap_const _)
theorem inclusion_value {i x : M} (mx : r x (U 0)) : h.value (inclusion (h:=h) I U i) x=single (h:=h) I (U 1) i x := by
  simp only [inclusion,h.table_val _ _ _ _ mx,h.first_pair,h.second_pair]
theorem inclusion_linear (ring : RingAxioms h R) (A : RightModule h R U) {i : M} (mi : r i I) :
    Linear h (R 0) U (fields N I R U) (inclusion (h:=h) I U i) := by
  let D := module N A ring (I:=I)
  obtain ⟨_,fn,_⟩ := h.table_function (single_class (U 1) (h.classMap_const I) h.classMap_first h.classMap_second) i (U 0)
  have m {x : M} (mx : r x (U 0)) := single_mem N A mi mx
  refine ⟨h.IsFunction_of_values fn (fun x mx => (inclusion_value mx).symm ▸ m mx),?_,?_⟩
  · intro x mx y my
    rw [inclusion_value (h.bin_mem A.add_func mx my),inclusion_value mx,inclusion_value my]
    apply h.function_ext (func N (m (h.bin_mem A.add_func mx my))) (func N (h.bin_mem D.add_func (m mx) (m my)))
    intro j mj
    rw [show fields N I R U 2=addition (h:=h) I (U 2) (carrier N I U) from rfl,single_value _ mj,addValue N (m mx) (m my) mj,single_value _ mj,single_value _ mj]
    split <;> first | rfl | exact (A.zero_add _ A.zero_mem).symm
  · intro s ms x mx
    rw [inclusion_value (h.bin_mem A.smul_func ms mx),inclusion_value mx]
    apply h.function_ext (func N (m (h.bin_mem A.smul_func ms mx))) (func N (h.bin_mem D.smul_func ms (m mx)))
    intro j mj
    rw [show fields N I R U 3=smul N I R U from rfl,single_value _ mj,smulValue N ms (m mx) mj,single_value _ mj]
    split <;> first | rfl | exact (A.smul_zero _ ms).symm

def projection (I : M) (U : Fields M) (i : M) := h.table _ (h.classMap_second.apply h h.classMap_first) i (carrier N I U)
theorem projection_value {v i : M} (mv : r v (carrier N I U)) : h.value (projection N I U i) v=h.value v i := by
  simp only [projection,h.table_val _ _ _ _ mv,h.second_pair,h.first_pair]
theorem projection_linear (ring : RingAxioms h R) (A : RightModule h R U) {i : M} (mi : r i I) :
    Linear h (R 0) (fields N I R U) U (projection N I U i) := by
  let D := module N A ring (I:=I)
  obtain ⟨_,fn,_⟩ := h.table_function (h.classMap_second.apply h h.classMap_first) i (carrier N I U)
  refine ⟨h.IsFunction_of_values fn (fun v mv => (projection_value N mv).symm ▸ entry_mem N mv mi),?_,?_⟩
  · exact fun x mx y my => (projection_value N (h.bin_mem D.add_func mx my)).trans ((addValue N mx my mi).trans
      (congrArg₂ (h.bin (U 2)) (projection_value N mx).symm (projection_value N my).symm))
  · exact fun s ms x mx => (projection_value N (h.bin_mem D.smul_func ms mx)).trans ((smulValue N ms mx mi).trans
      (congrArg (h.bin (U 3) s) (projection_value N mx).symm))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
