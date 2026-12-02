import WvpCpc.GBC.CoherentEndHom
import WvpCpc.GBC.FreeCoefficients

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) (I : M) (R : RingFields M) (U : Fields M)

private def entries : RingFields M := ![U 0,U 1,U 1,U 2,U 3]
def carrier := FreeModule.carrier N (entries U) I
theorem mem_carrier {v : M} : r v (carrier N I U) ↔ IsFunction r I (U 0) v ∧
    ∃ w, r w (N.words I) ∧ ∀ i, r i I → h.value v i≠U 1 → r i (h.range w) := FreeModule.mem_carrier N (entries U)

private def scalarAt (p : M) := h.bin (U 3) (h.first (h.first p)) (h.value (h.second (h.first p)) (h.second p))
private theorem scalarAt_class : h.ClassMap (scalarAt (h:=h) U) :=
  ((h.classMap_const _).apply h (h.classMap_first.comp h h.classMap_first)).apply h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)
def scale (s v : M) := h.table _ (scalarAt_class (h:=h) U) (h.opair s v) I
theorem scale_class {s v : M → M} (cs : h.ClassMap s) (cv : h.ClassMap v) :
    h.ClassMap (fun p => scale (h:=h) I U (s p) (v p)) :=
  (scalarAt_class (h:=h) U).table_params h (cs.pair h cv) (h.classMap_const _)
theorem scale_value {s v i : M} (mi : r i I) :
    h.value (scale (h:=h) I U s v) i=h.bin (U 3) s (h.value v i) := by
  simp only [scale,h.table_val _ _ _ _ mi,scalarAt,h.first_pair,h.second_pair]

def smul := operation (R 0) (carrier N I U) (scale_class I U h.classMap_first h.classMap_second)
def fields : Fields M := ![carrier N I U,constantMap h I (U 1),addition (h:=h) I (U 2) (carrier N I U),smul N I R U]
variable {R U I}
theorem func {v : M} (m : r v (carrier N I U)) : IsFunction r I (U 0) v := ((mem_carrier N I U).1 m).1
theorem entry_mem {i v : M} (m : r v (carrier N I U)) (mi : r i I) : r (h.value v i) (U 0) := h.value_mem (func N m) mi

variable (A : RightModule h R U)
include A in
theorem zero_mem : r (constantMap h I (U 1)) (carrier N I U) := by
  obtain ⟨w,mw⟩ := FreeModule.empty_word N I
  obtain ⟨_,f,_⟩ := h.table_function (h.classMap_const (U 1)) h.emptySet I
  exact (mem_carrier N I U).2 ⟨h.IsFunction_of_values f (fun i mi => (constantMap_value h (U 1) mi).symm ▸ A.zero_mem),
    w,mw,fun i mi ne => (ne (constantMap_value h _ mi)).elim⟩

include A in
theorem sum_mem {v w : M} (mv : r v (carrier N I U)) (mw : r w (carrier N I U)) :
    r (sumMap (h:=h) I (U 2) v w) (carrier N I U) := by
  obtain ⟨s,ms,ev⟩ := FreeModule.common_support N (entries U) mv mw
  refine (mem_carrier N I U).2 ⟨sumMap_func A.add_func (func N mv) (func N mw),s,ms,fun i mi ne => ev i mi ?_⟩
  by_contra! both
  apply ne
  exact (sumMap_value (U 2) mi).trans ((congrArg₂ (h.bin (U 2)) both.1 both.2).trans (A.zero_add _ A.zero_mem))

include A in
theorem scale_mem {s v : M} (ms : r s (R 0)) (mv : r v (carrier N I U)) : r (scale (h:=h) I U s v) (carrier N I U) := by
  obtain ⟨fv,w,mw,cover⟩ := (mem_carrier N I U).1 mv
  obtain ⟨_,f,ev⟩ := h.table_function (scalarAt_class (h:=h) U) (h.opair s v) I
  refine (mem_carrier N I U).2 ⟨h.IsFunction_of_values f (fun i mi => (scale_value I U mi).symm ▸ h.bin_mem A.smul_func ms (h.value_mem fv mi)),w,mw,fun i mi ne => cover i mi ?_⟩
  exact fun e => ne ((scale_value I U mi).trans ((congrArg (h.bin (U 3) s) e).trans (A.smul_zero _ ms)))

include A in
private theorem neg_mem {v : M} (mv : r v (carrier N I U)) : r (h.compose v A.toAdditive.negMap) (carrier N I U) := by
  obtain ⟨fv,w,mw,cover⟩ := (mem_carrier N I U).1 mv
  refine (mem_carrier N I U).2 ⟨h.compose_function fv A.toAdditive.negMap_function,w,mw,fun i mi ne => cover i mi ?_⟩
  intro e
  apply ne
  rw [h.compose_value fv mi,e]
  exact congrArg Subtype.val (neg_zero (G:=A.toAdditive.Element))

theorem addValue {v w i : M} (mv : r v (carrier N I U)) (mw : r w (carrier N I U)) (mi : r i I) :
    h.value (h.bin (addition (h:=h) I (U 2) (carrier N I U)) v w) i=h.bin (U 2) (h.value v i) (h.value w i) :=
  (congrArg (h.value · i) (addition_eq mv mw)).trans (sumMap_value _ mi)
theorem smulValue {s v i : M} (ms : r s (R 0)) (mv : r v (carrier N I U)) (mi : r i I) :
    h.value (h.bin (smul N I R U) s v) i=h.bin (U 3) s (h.value v i) := by
  have ev := operation_value (scale_class I U h.classMap_first h.classMap_second) ms mv
  exact (congrArg (h.value · i) (by simpa only [h.first_pair,h.second_pair] using ev)).trans (scale_value I U mi)

include A in
theorem module (ring : RingAxioms h R) : RightModule h R (fields N I R U) := by
  let H := carrier N I U
  have add := pointwise_additive A.toAdditive (fun _ => func N) (zero_mem N A (I:=I)) (sum_mem N A) (neg_mem N A)
  have scaleF : IsFunction r (R 0) (h.functions H H) (smul N I R U) := by
    apply operation_func
    intro s ms v mv
    simpa only [h.first_pair,h.second_pair] using scale_mem N A ms mv
  have ext {v w : M} (mv : r v H) (mw : r w H) := h.function_ext (func N mv) (func N mw)
  have am {v w : M} (mv : r v H) (mw : r w H) := h.bin_mem add.add_func mv mw
  have sm {s v : M} (ms : r s (R 0)) (mv : r v H) := h.bin_mem scaleF ms mv
  have z := zero_mem N A (I:=I)
  refine ⟨add,scaleF,?_,?_,?_,?_,?_,?_⟩
  · intro v mv
    apply ext (sm ring.one_mem mv) mv
    intro i mi
    rw [smulValue N ring.one_mem mv mi]
    exact A.one_smul _ (entry_mem N mv mi)
  · intro s ms t mt v mv
    apply ext (sm (h.bin_mem ring.mul_func mt ms) mv) (sm ms (sm mt mv))
    intro i mi
    rw [smulValue N (h.bin_mem ring.mul_func mt ms) mv mi,smulValue N ms (sm mt mv) mi,smulValue N mt mv mi,A.mul_smul _ ms _ mt _ (entry_mem N mv mi)]
  · intro s ms v mv w mw
    apply ext (sm ms (am mv mw)) (am (sm ms mv) (sm ms mw))
    intro i mi
    rw [smulValue N ms (am mv mw) mi,addValue N mv mw mi,addValue N (sm ms mv) (sm ms mw) mi,smulValue N ms mv mi,smulValue N ms mw mi,
      A.smul_add _ ms _ (entry_mem N mv mi) _ (entry_mem N mw mi)]
  · intro s ms
    apply ext (sm ms z) z
    intro i mi
    rw [smulValue N ms z mi,constantMap_value h _ mi,A.smul_zero _ ms]
  · intro s ms t mt v mv
    apply ext (sm (h.bin_mem ring.add_func ms mt) mv) (am (sm ms mv) (sm mt mv))
    intro i mi
    rw [smulValue N (h.bin_mem ring.add_func ms mt) mv mi,addValue N (sm ms mv) (sm mt mv) mi,smulValue N ms mv mi,smulValue N mt mv mi,
      A.add_smul _ ms _ mt _ (entry_mem N mv mi)]
  · intro v mv
    apply ext (sm ring.zero_mem mv) z
    intro i mi
    rw [smulValue N ring.zero_mem mv mi,constantMap_value h _ mi,A.zero_smul _ (entry_mem N mv mi)]

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
