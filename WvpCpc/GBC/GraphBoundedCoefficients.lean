import WvpCpc.GBC.HomCoordinates
import WvpCpc.GBC.CountableModuleFunctor

namespace Cotorsion.GBC.BoundedGraph.ModuleFunctor
open Wilson InternalModule FreeModule InternalInteger.HomFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
variable {I : M} (B : ModuleFunctor h (InternalInteger.fields N) I)
local notation "K" => Coefficients.integer N
noncomputable section

def arrowTable (X Y : M) := h.table _ (B.map_class (h.classMap_const X) (h.classMap_const Y) h.classMap_second) h.emptySet (graphHoms h X Y)

theorem arrowTable_value {X Y f : M} (mf : IsGraphHom r X Y f) : h.value (B.arrowTable N X Y) f=B.map X Y f := by
  rw [arrowTable,h.table_val _ _ _ _ ((mem_graphHoms h).2 mf)]
  simp only [h.second_pair]

theorem arrowTable_linear {X Y : M} (mx : r X (objects h I)) (my : r Y (objects h I)) :
    LinearFamily N (graphHoms h X Y) (B.obj X) (B.obj Y) (B.arrowTable N X Y) := by
  refine ⟨fun f mf => ?_⟩
  have gf := (mem_graphHoms h).1 mf
  rw [B.arrowTable_value N gf]
  exact B.linear _ _ _ mx my gf

theorem bounded_coordinates (small : B.AlmostFull N) {X Y : M} (mx : r X (objects h I)) (my : r Y (objects h I)) :
    ∃ e, Coordinates N (graphHoms h X Y) (B.obj X) (B.obj Y) (B.arrowTable N X Y) e := by
  classical
  obtain ⟨e,inj,surj,add,base⟩ := small X Y mx my
  let J := graphHoms h X Y
  refine ⟨e,inj,surj,?_,?_⟩
  · intro f lf g lg t lt ev
    let u : Vector K J := ⟨_,h.value_mem inj.func (mem_homs.2 lf)⟩
    let v : Vector K J := ⟨_,h.value_mem inj.func (mem_homs.2 lg)⟩
    let w : Vector K J := ⟨_,h.value_mem inj.func (mem_homs.2 lt)⟩
    change w.1=(u+v).1
    apply congrArg Subtype.val
    apply FreeModule.ext K
    intro i
    apply Subtype.ext
    exact (add _ (mem_homs.2 lf) _ (mem_homs.2 lg) _ (mem_homs.2 lt) ev i.1 ((mem_graphHoms h).1 i.2)).trans
      (congrArg Subtype.val (coeff_add K u v i)).symm
  · intro f mf
    have gf := (mem_graphHoms h).1 mf
    rw [B.arrowTable_value N gf]
    apply h.function_ext (isFunction N (InternalInteger.fields N) (h.value_mem inj.func (mem_homs.2 (B.linear _ _ _ mx my gf))))
      (isFunction N (InternalInteger.fields N) (basis_mem K mf))
    intro d md
    rw [basis_val K md]
    by_cases eq : f=d
    · exact (base _ gf _ ((mem_graphHoms h).1 md)).1 eq |>.trans (if_pos eq).symm
    · exact (base _ gf _ ((mem_graphHoms h).1 md)).2 eq |>.trans (if_neg eq).symm

theorem bounded_unique_combination (small : B.AlmostFull N) {X Y f : M}
    (mx : r X (objects h I)) (my : r Y (objects h I))
    (lf : Linear h (InternalInteger.carrier N) (B.obj X) (B.obj Y) f) :
    ∃! v, r v (coefficients K (graphHoms h X Y)) ∧
      combination N (graphHoms h X Y) (B.obj X) (B.obj Y) (B.arrowTable N X Y) v=f := by
  obtain ⟨_,E⟩ := B.bounded_coordinates N small mx my
  exact E.unique_combination (B.arrowTable_linear N mx my) (B.module X mx) (B.module Y my) lf

end
end Cotorsion.GBC.BoundedGraph.ModuleFunctor
