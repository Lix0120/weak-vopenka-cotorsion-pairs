import WvpCpc.GBC.GraphBoundedCoefficients
import WvpCpc.GBC.HomCombinationNaturality

namespace Cotorsion.GBC
open Wilson InternalModule FreeModule InternalInteger.HomFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace Model

theorem compose_assoc_values {X Y Z W f g k : M} (ff : IsFunction r X Y f) (fg : IsFunction r Y Z g) (fk : IsFunction r Z W k) :
    h.compose (h.compose f g) k=h.compose f (h.compose g k) := by
  apply h.function_ext (h.compose_function (h.compose_function ff fg) fk) (h.compose_function ff (h.compose_function fg fk))
  intro x mx
  rw [h.compose_value (h.compose_function ff fg) mx,h.compose_value ff mx,h.compose_value ff mx,h.compose_value fg (h.value_mem ff mx)]

theorem compose_identity_values {X Y f : M} (ff : IsFunction r X Y f) : h.compose f (h.identity Y)=f :=
  h.function_ext (h.compose_function ff (h.identity_function _)) ff (fun _ mx => (h.compose_value ff mx).trans (h.identity_value (h.value_mem ff mx)))

theorem identity_compose_values {X Y f : M} (ff : IsFunction r X Y f) : h.compose (h.identity X) f=f :=
  h.function_ext (h.compose_function (h.identity_function _) ff) ff (fun _ mx => (h.compose_value (h.identity_function _) mx).trans (congrArg (h.value f) (h.identity_value mx)))

end Model

namespace BoundedGraph
variable (h)

def postcompose (X Y k : M) := h.table _ (h.classMap_compose h.classMap_second (h.classMap_const k)) h.emptySet (graphHoms h X Y)

theorem postcompose_value {X Y k f : M} (gf : IsGraphHom r X Y f) : h.value (postcompose h X Y k) f=h.compose f k := by
  rw [postcompose,h.table_val _ _ _ _ ((mem_graphHoms h).2 gf)]
  simp only [h.second_pair]

theorem postcompose_function {X Y Z k : M} (gx : IsGraph r X) (gz : IsGraph r Z) (gk : IsGraphHom r Y Z k) :
    IsFunction r (graphHoms h X Y) (graphHoms h X Z) (postcompose h X Y k) := by
  obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_compose h.classMap_second (h.classMap_const k)) h.emptySet (graphHoms h X Y)
  apply h.IsFunction_of_values ff
  intro f mf
  have gf := (mem_graphHoms h).1 mf
  rw [← postcompose,postcompose_value h gf]
  exact (mem_graphHoms h).2 (IsGraphHom.comp (h:=h) gx gz gf gk)

end BoundedGraph

namespace InternalModule.GraphModuleFunctor
variable (N : NaturalNumbers h) (E : GraphModuleFunctor h (InternalInteger.fields N))

def arrowTable (X Y : M) := h.table _ (((h.classMap_const X).pair h ((h.classMap_const Y).pair h h.classMap_second)).comp h E.arrow_class) h.emptySet (graphHoms h X Y)

theorem arrowTable_value {X Y f : M} (gf : IsGraphHom r X Y f) : h.value (E.arrowTable N X Y) f=E.map X Y f := by
  rw [arrowTable,h.table_val _ _ _ _ ((mem_graphHoms h).2 gf)]
  exact congrArg (E.map X Y) (h.second_pair _ _)

theorem arrowTable_linear {X Y : M} (gx : IsGraph r X) (gy : IsGraph r Y) :
    LinearFamily N (graphHoms h X Y) (E.obj X) (E.obj Y) (E.arrowTable N X Y) := by
  refine ⟨fun f mf => ?_⟩
  have gf := (mem_graphHoms h).1 mf
  rw [E.arrowTable_value N gf]
  exact E.linear _ _ _ gx gy gf

end InternalModule.GraphModuleFunctor
end
end Cotorsion.GBC
