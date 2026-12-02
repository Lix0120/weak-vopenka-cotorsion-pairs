import WvpCpc.GBC.HomCoordinates

namespace Cotorsion.GBC.InternalInteger.HomFamily
open InternalModule FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
local notation "K" => Coefficients.integer N
noncomputable section

theorem naturality {I J f g a l b v : M} {X Y X' Y' : Fields M} (F : LinearFamily N I X Y f) (G : LinearFamily N J X' Y' g)
    (A : RightModule h (fields N) X) (B : RightModule h (fields N) Y) (A' : RightModule h (fields N) X') (B' : RightModule h (fields N) Y')
    (pa : IsFunction r I J a) (pl : Linear h (carrier N) X X' l) (pb : Linear h (carrier N) Y Y' b)
    (square : ∀ i, r i I → h.compose (h.value f i) b=h.compose l (h.value g (h.value a i))) (mv : r v (coefficients K I)) :
    h.compose (combination N I X Y f v) b=h.compose l (combination N J X' Y' g (h.value (FreeModule.map K I J a) v)) := by
  let push := FreeModule.map K I J a
  have lin := map_linear K pa
  have ms := h.value_mem lin.func mv
  have tv := F.linear_combination A B mv
  have tw := G.linear_combination A' B' ms
  apply h.function_ext (h.compose_function tv.func pb.func) (h.compose_function pl.func tw.func)
  intro x mx
  have ml := h.value_mem pl.func mx
  rw [h.compose_value tv.func mx,h.compose_value pl.func mx,combination_value N mx,combination_value N ml]
  let left := lift K I Y (row h I f x)
  let right := lift K J Y' (row h J g (h.value l x))
  have ll := (lift_spec K B (F.row_function mx)).1
  have rl := (lift_spec K B' (G.row_function ml)).1
  let P := h.compose left b
  let Q := h.compose push right
  have linP := Linear.compose h (FreeModule.module K I) ll pb
  have linQ := Linear.compose h (FreeModule.module K I) lin rl
  rw [show h.value b (evaluate N I Y f x v)=h.value P v from (h.compose_value ll.func mv).symm,
    show evaluate N J Y' g (h.value l x) (h.value push v)=h.value Q v from (h.compose_value lin.func mv).symm]
  apply linear_eq_of_support K B' linP linQ ⟨v,mv⟩
  intro i _
  have mi := i.2
  have mb := basis_mem K mi
  have ma := h.value_mem pa mi
  calc
    h.value P (basis K I i.1) = h.value b (evaluate N I Y f x (basis K I i.1)) := h.compose_value ll.func mb
    _ = h.value b (h.bin f i.1 x) := congrArg (h.value b) (F.evaluate_basis B mx mi)
    _ = h.value (h.compose (h.value f i.1) b) x := (h.compose_value (F.linear _ mi).func mx).symm
    _ = h.bin g (h.value a i.1) (h.value l x) := (congrArg (fun t => h.value t x) (square _ mi)).trans (h.compose_value pl.func mx)
    _ = evaluate N J Y' g (h.value l x) (basis K J (h.value a i.1)) := (G.evaluate_basis B' ml ma).symm
    _ = evaluate N J Y' g (h.value l x) (h.value push (basis K I i.1)) := congrArg _ (map_basis K pa mi).symm
    _ = h.value Q (basis K I i.1) := (h.compose_value lin.func mb).symm

end
end Cotorsion.GBC.InternalInteger.HomFamily
