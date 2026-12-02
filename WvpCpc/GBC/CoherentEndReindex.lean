import WvpCpc.GBC.CoherentEndShift
import WvpCpc.GBC.CoherentEndProduct

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I : M} {R : RingFields M} {U : Fields M}

structure Reindex (h : Model r classes) (I : M) where
  active : Set M
  active_class : active ∈ classes
  back : M → M
  back_class : h.ClassMap back
  back_mem : ∀ i, r i I → i ∈ active → r (back i) I
  forward : M → M
  forward_class : h.ClassMap forward
  forward_mem : ∀ i, r i I → r (forward i) I
  inverse : ∀ i, r i I → i ∈ active → forward (back i)=i

namespace Reindex
variable (T : Reindex h I)

private def entry (z p : M) := if h.second p ∈ T.active then h.value (h.first p) (T.back (h.second p)) else z
private theorem entry_class (z : M) : h.ClassMap (T.entry z) := Model.ClassMap.ite h (h.classMap_second.preimage h T.active_class)
  (h.classMap_first.apply h (h.classMap_second.comp h T.back_class)) (h.classMap_const _)
def vector (z v : M) := h.table _ (T.entry_class z) v I
theorem vector_class (z : M) : h.ClassMap (T.vector z) := (T.entry_class z).table h (h.classMap_const _)
theorem vector_value {v i : M} (z : M) (mi : r i I) :
    h.value (T.vector z v) i=if i ∈ T.active then h.value v (T.back i) else z := by
  simp only [vector,h.table_val _ _ _ _ mi,entry,h.first_pair,h.second_pair]

theorem vector_mem (A : RightModule h R U) {v : M} (mv : r v (carrier N I U)) : r (T.vector (U 1) v) (carrier N I U) := by
  obtain ⟨fv,w,mw,cover⟩ := (mem_carrier N I U).1 mv
  obtain ⟨n,mn,fw⟩ := N.mem_words.1 mw
  obtain ⟨_,k,fk,ek,_⟩ := T.forward_class.onSet h I
  have fk' := h.IsFunction_of_values fk (fun i mi => (ek i mi).symm ▸ T.forward_mem i mi)
  have fkW := h.compose_function fw fk'
  obtain ⟨_,fn,_⟩ := h.table_function (T.entry_class (U 1)) v I
  refine (mem_carrier N I U).2 ⟨h.IsFunction_of_values fn (fun i mi => ?_),_,N.mem_words.2 ⟨n,mn,fkW⟩,fun i mi ne => ?_⟩
  · change r (h.value (T.vector (U 1) v) i) (U 0)
    rw [T.vector_value _ mi]; split
    next hi => exact h.value_mem fv (T.back_mem i mi hi)
    next _ => exact A.zero_mem
  · by_cases a : i ∈ T.active
    · have bi := T.back_mem i mi a
      have nz : h.value v (T.back i)≠U 1 := fun e=>ne ((T.vector_value _ mi).trans ((if_pos a).trans e))
      obtain ⟨j,mj,e⟩ := (FreeModule.word_range fw).1 (cover _ bi nz)
      exact (FreeModule.word_range fkW).2 ⟨j,mj,(h.compose_value fw mj).trans ((ek _ (h.value_mem fw mj)).trans ((congrArg T.forward e).trans (T.inverse i mi a)))⟩
    · exact (ne ((T.vector_value _ mi).trans (if_neg a))).elim

def map (U : Fields M) := h.table _ (h.classMap_second.comp h (T.vector_class (U 1))) h.emptySet (carrier N I U)
theorem value {v : M} (mv : r v (carrier N I U)) : h.value (T.map N U) v=T.vector (U 1) v := by
  simp only [map,h.table_val _ _ _ _ mv,Function.comp_apply,h.second_pair]
theorem map_linear (ring : RingAxioms h R) (A : RightModule h R U) :
    Linear h (R 0) (fields N I R U) (fields N I R U) (T.map N U) := by
  let D := module N A ring (I:=I)
  obtain ⟨_,fn,_⟩ := h.table_function (h.classMap_second.comp h (T.vector_class (U 1))) h.emptySet (carrier N I U)
  have val {v i : M} (mv : r v (carrier N I U)) (mi : r i I) := (congrArg (h.value · i) (T.value N mv)).trans (T.vector_value (U 1) mi)
  have ft : IsFunction r (carrier N I U) (carrier N I U) (T.map N U) := h.IsFunction_of_values fn (fun v mv => (T.value N mv).symm ▸ T.vector_mem N A mv)
  refine ⟨ft,?_,?_⟩
  · intro v mv w mw
    apply h.function_ext (func N (h.value_mem ft (h.bin_mem D.add_func mv mw))) (func N (h.bin_mem D.add_func (h.value_mem ft mv) (h.value_mem ft mw)))
    intro i mi
    refine (val (h.bin_mem D.add_func mv mw) mi).trans ((Eq.trans ?_ (congrArg₂ (h.bin (U 2)) (val mv mi).symm (val mw mi).symm)).trans (addValue N (h.value_mem ft mv) (h.value_mem ft mw) mi).symm)
    split_ifs with a
    · exact addValue N mv mw (T.back_mem i mi a)
    · exact (A.zero_add _ A.zero_mem).symm
  · intro s ms v mv
    apply h.function_ext (func N (h.value_mem ft (h.bin_mem D.smul_func ms mv))) (func N (h.bin_mem D.smul_func ms (h.value_mem ft mv)))
    intro i mi
    refine (val (h.bin_mem D.smul_func ms mv) mi).trans ((Eq.trans ?_ (congrArg (h.bin (U 3) s) (val mv mi).symm)).trans (smulValue N ms (h.value_mem ft mv) mi).symm)
    split_ifs with a
    · exact smulValue N ms mv (T.back_mem i mi a)
    · exact (A.smul_zero s ms).symm

end Reindex
namespace Shift

def right (S : CoherentEnd.Shift h I) : Reindex h I where
  active := {i | i≠S.head}
  active_class := h.class_neg (h.classMap_id.equalizer h (h.classMap_const _))
  back := S.prev
  back_class := S.prev_class
  back_mem i mi _ := S.prev_mem i mi
  forward := S.next
  forward_class := S.next_class
  forward_mem := S.next_mem
  inverse := S.next_prev
def left (S : CoherentEnd.Shift h I) : Reindex h I where
  active := {i | i=i}
  active_class := h.classMap_id.equalizer h h.classMap_id
  back := S.next
  back_class := S.next_class
  back_mem i mi _ := S.next_mem i mi
  forward := S.prev
  forward_class := S.prev_class
  forward_mem := S.prev_mem
  inverse i mi _ := S.prev_next i mi

end Shift
end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
