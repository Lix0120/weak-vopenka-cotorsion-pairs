import WvpCpc.GBC.GraphArrowFamilies
import WvpCpc.GBC.SupportSections

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def precompose (h : Model r classes) (X Y k : M) := h.table _ (h.classMap_compose h.classMap_first h.classMap_second) k (graphHoms h X Y)

theorem precompose_class {X Y k : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (ck : h.ClassMap k) :
    h.ClassMap (fun t=>precompose h (X t) (Y t) (k t)) :=
  (h.classMap_compose h.classMap_first h.classMap_second).table_params h ck (classMap_graphHoms h cx cy)

theorem precompose_value (h : Model r classes) {X Y k f : M} (gf : IsGraphHom r X Y f) : h.value (precompose h X Y k) f=h.compose k f := by
  simp only [precompose,h.table_val _ _ _ _ ((mem_graphHoms h).2 gf),h.first_pair,h.second_pair]

theorem precompose_function (h : Model r classes) {X Y Z k : M} (gx : IsGraph r X) (gz : IsGraph r Z) (gk : IsGraphHom r X Y k) :
    IsFunction r (graphHoms h Y Z) (graphHoms h X Z) (precompose h Y Z k) := by
  obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_compose h.classMap_first h.classMap_second) k (graphHoms h Y Z)
  apply h.IsFunction_of_values ff
  intro f mf
  rw [← precompose,precompose_value h ((mem_graphHoms h).1 mf)]
  exact (mem_graphHoms h).2 (IsGraphHom.comp (h:=h) gx gz gk ((mem_graphHoms h).1 mf))

namespace Charts
variable {H Y I S : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (gY : IsGraph r Y)
variable (k : Coefficients h)

def res (U V : M) := D.factor V (D.inc U)

include sub gH in
theorem res_hom {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    IsGraphHom r (D.rep U) (D.rep V) (D.res U V) := ((mem_graphInjections h).1
      (D.factor_inj sub (D.rep_graph sub hu) hv (D.inc_inj sub gH hu) ((D.chart _ hu).range_eq.symm ▸ uv))).1

include sub gH in
theorem res_inc {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :
    h.compose (D.res U V) (D.inc V)=D.inc U := D.factor_expand hv (D.inc_inj sub gH hu) ((D.chart _ hu).range_eq.symm ▸ uv)

abbrev small (U : M) := r U (smallSubsets h H I)
abbrev coords (X Y : M) := FreeModule.coefficients k (graphHoms h X Y)

def precomposeCoefficients (X Y Z f : M) := FreeModule.map k (graphHoms h Y Z) (graphHoms h X Z) (precompose h Y Z f)

def CompatibleVectors (z : M → M) :=
  (∀ U, small (h:=h) (H:=H) (I:=I) U → r (z U) (coords k (D.rep U) Y)) ∧
  ∀ U, small (h:=h) (H:=H) (I:=I) U → ∀ V, small (h:=h) (H:=H) (I:=I) V → SubsetOf r U V →
    h.value (precomposeCoefficients k (D.rep U) (D.rep V) Y (D.res U V)) (z V)=z U

end Charts
end
end Cotorsion.GBC.BoundedGraph
