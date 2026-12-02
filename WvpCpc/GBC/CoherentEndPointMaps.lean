import WvpCpc.GBC.CoherentEndProduct

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {X Y Z : Fields M}

def additiveMap (A : RightModule h R X) (B : RightModule h R Y) {f : M} (F : Linear h (R 0) X Y f) : A.toAdditive.Element →+ B.toAdditive.Element :=
  AddMonoidHom.mk' (fun x => ⟨_,h.value_mem F.func x.2⟩) (fun x y => Subtype.ext (F.map_add _ x.2 _ y.2))

namespace DirectSum
variable (N : NaturalNumbers h) {I : M}
def map (I : M) (X : Fields M) (f : M) := h.table _ (h.classMap_compose h.classMap_second (h.classMap_const f)) h.emptySet (carrier N I X)
theorem map_value {f v : M} (mv : r v (carrier N I X)) : h.value (map N I X f) v=h.compose v f := by
  simp only [map,h.table_val _ _ _ _ mv,h.second_pair]
theorem map_entry {f v i : M} (mv : r v (carrier N I X)) (mi : r i I) : h.value (h.value (map N I X f) v) i=h.value f (h.value v i) :=
  (congrArg (h.value · i) (map_value N mv)).trans (h.compose_value (func N mv) mi)
theorem map_linear (ring : RingAxioms h R) (A : RightModule h R X) (B : RightModule h R Y) {f : M} (F : Linear h (R 0) X Y f) :
    Linear h (R 0) (fields N I R X) (fields N I R Y) (map N I X f) := by
  let D := module N A ring (I:=I)
  let E := module N B ring (I:=I)
  obtain ⟨_,ft,_⟩ := h.table_function (h.classMap_compose h.classMap_second (h.classMap_const f)) h.emptySet (carrier N I X)
  have code : IsFunction r (carrier N I X) (carrier N I Y) (map N I X f) := by
    apply h.IsFunction_of_values ft
    intro v mv
    obtain ⟨fv,w,mw,supp⟩ := (mem_carrier N I X).1 mv
    erw [map_value N mv]
    exact (mem_carrier N I Y).2 ⟨h.compose_function fv F.func,w,mw,fun i mi ne => supp i mi (fun e =>
      ne ((h.compose_value fv mi).trans ((congrArg (h.value f) e).trans (F.map_zero h A B))))⟩
  refine ⟨code,?_,?_⟩
  · intro v mv w mw
    apply h.function_ext (func N (h.value_mem code (h.bin_mem D.add_func mv mw))) (func N (h.bin_mem E.add_func (h.value_mem code mv) (h.value_mem code mw)))
    intro i mi
    exact (map_entry N (h.bin_mem D.add_func mv mw) mi).trans ((congrArg (h.value f) (addValue N mv mw mi)).trans
      ((F.map_add _ (entry_mem N mv mi) _ (entry_mem N mw mi)).trans ((congrArg₂ (h.bin (Y 2)) (map_entry N mv mi).symm (map_entry N mw mi).symm).trans
        (addValue N (h.value_mem code mv) (h.value_mem code mw) mi).symm)))
  · intro s ms v mv
    apply h.function_ext (func N (h.value_mem code (h.bin_mem D.smul_func ms mv))) (func N (h.bin_mem E.smul_func ms (h.value_mem code mv)))
    intro i mi
    exact (map_entry N (h.bin_mem D.smul_func ms mv) mi).trans ((congrArg (h.value f) (smulValue N ms mv mi)).trans
      ((F.map_smul _ ms _ (entry_mem N mv mi)).trans ((congrArg (h.bin (Y 3) s) (map_entry N mv mi).symm).trans (smulValue N ms (h.value_mem code mv) mi).symm)))


end DirectSum
end
end Cotorsion.GBC.InternalModule.CoherentEnd
