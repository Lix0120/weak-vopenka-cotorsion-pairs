import WvpCpc.GBC.GraphPrecomposition

namespace Cotorsion.GBC.InternalModule.GraphModuleFunctor
open Wilson FreeModule InternalInteger.HomFamily BoundedGraph Charts
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
variable (E : GraphModuleFunctor h (InternalInteger.fields N))
local notation "K" => Coefficients.integer N
noncomputable section

theorem combination_precompose {X Y Z f v : M} (gx : IsGraph r X) (gy : IsGraph r Y) (gz : IsGraph r Z)
    (gf : IsGraphHom r X Y f) (mv : r v (coords K Y Z)) :
    h.compose (E.map X Y f) (combination N (graphHoms h Y Z) (E.obj Y) (E.obj Z) (E.arrowTable N Y Z) v)=
      combination N (graphHoms h X Z) (E.obj X) (E.obj Z) (E.arrowTable N X Z) (h.value (precomposeCoefficients K X Y Z f) v) := by
  let J := graphHoms h Y Z
  let L := graphHoms h X Z
  let a := precompose h Y Z f
  let push := precomposeCoefficients K X Y Z f
  let F := E.arrowTable_linear N gy gz
  let G := E.arrowTable_linear N gx gz
  have fa := precompose_function h gx gz gf
  have lp := map_linear K fa
  have lf := E.linear _ _ _ gx gy gf
  have B := E.module Z gz
  apply h.function_ext (h.compose_function lf.func (F.linear_combination (E.module _ gy) B mv).func)
    (G.linear_combination (E.module _ gx) B (h.value_mem lp.func mv)).func
  intro x mx
  have my := h.value_mem lf.func mx
  rw [h.compose_value lf.func mx,combination_value N my,combination_value N mx]
  let y := h.value (E.map X Y f) x
  let p := lift K J (E.obj Z) (row h J (E.arrowTable N Y Z) y)
  let q := lift K L (E.obj Z) (row h L (E.arrowTable N X Z) x)
  have pl := (lift_spec K B (F.row_function my)).1
  have ql := (lift_spec K B (G.row_function mx)).1
  have LQ := lp.compose h (FreeModule.module K J) ql
  have eq := linear_eq_of_support K B pl LQ (⟨v,mv⟩ : Vector K J) (fun i _ => ?_)
  · exact eq.trans (h.compose_value lp.func mv)
  · have gi := (mem_graphHoms h).1 i.2
    have mi := h.value_mem fa i.2
    have gfi := IsGraphHom.comp (h:=h) gx gz gf gi
    change h.value p (basis K J i.1)=h.value (h.compose push q) (basis K J i.1)
    refine Eq.trans ?_ (h.compose_value lp.func (basis_mem K i.2)).symm
    refine (F.evaluate_basis B my i.2).trans (Eq.trans ?_ ((G.evaluate_basis B mx mi).symm.trans
      (congrArg (InternalInteger.HomFamily.evaluate N L (E.obj Z) (E.arrowTable N X Z) x) (map_basis K fa i.2).symm)))
    change h.value (h.value (E.arrowTable N Y Z) i.1) y = h.value (h.value (E.arrowTable N X Z) (h.value (precompose h Y Z f) i.1)) x
    rw [E.arrowTable_value N gi,precompose_value h gi,E.arrowTable_value N gfi]
    exact (h.compose_value lf.func mx).symm.trans (congrArg (fun t => h.value t x) (E.comp _ _ _ _ _ gx gy gz gf gi))

end
end Cotorsion.GBC.InternalModule.GraphModuleFunctor
