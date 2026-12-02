import WvpCpc.GBC.GraphCountableCoefficients

namespace Cotorsion.GBC
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem Model.ClassMap.tables {F : M → M → M} (cf : ∀ t, h.ClassMap (F t)) {a d : M → M}
    (cd : h.ClassMap d) (cu : h.ClassMap (fun p => F (h.first p) (h.opair (a (h.first p)) (h.second p)))) :
    h.ClassMap (fun t => h.table _ (cf t) (a t) (d t)) := by
  let z := fun p => F (h.first p) (h.opair (a (h.first p)) (h.second p))
  have c := cu.table h cd
  have e (t : M) : h.table _ (cf t) (a t) (d t)=h.table z cu t (d t) := by
    apply h.extensional
    intro y
    simp only [h.mem_table,z,h.first_pair,h.second_pair]
  exact (funext e).symm ▸ c

namespace InternalInteger.HomFamily
variable (N : NaturalNumbers h)
local notation "K" => Coefficients.integer N

theorem row_params {I g x : M → M} (ci : h.ClassMap I) (cg : h.ClassMap g) (cx : h.ClassMap x) :
    h.ClassMap (fun t => row h (I t) (g t) (x t)) := by
  unfold row
  apply Model.ClassMap.tables _ ci
  change h.ClassMap (fun p => h.bin (g (h.first p)) (h.second (h.opair (x (h.first p)) (h.second p))) (h.first (h.opair (x (h.first p)) (h.second p))))
  simp only [h.first_pair,h.second_pair]
  exact ((h.classMap_first.comp h cg).apply h h.classMap_second).apply h (h.classMap_first.comp h cx)

theorem evaluate_params {I g x v : M → M} {Y : M → Fields M} (ci : h.ClassMap I) (cg : h.ClassMap g)
    (cy : ∀ n, h.ClassMap (fun p => Y p n)) (cx : h.ClassMap x) (cv : h.ClassMap v) :
    h.ClassMap (fun p => evaluate N (I p) (Y p) (g p) (x p) (v p)) :=
  (lift_class K (I:=I) (X:=Y) (f:=fun p => row h (I p) (g p) (x p)) ci cy (row_params ci cg cx)).apply h cv

theorem combination_params {I g v : M → M} {X Y : M → Fields M} (ci : h.ClassMap I) (cg : h.ClassMap g)
    (cx : h.ClassMap (fun p => X p 0)) (cy : ∀ n, h.ClassMap (fun p => Y p n)) (cv : h.ClassMap v) :
    h.ClassMap (fun p => combination N (I p) (X p) (Y p) (g p) (v p)) := by
  unfold combination
  apply Model.ClassMap.tables _ cx
  simp only [h.first_pair,h.second_pair]
  exact evaluate_params N (h.classMap_first.comp h ci) (h.classMap_first.comp h cg) (fun n => h.classMap_first.comp h (cy n))
    h.classMap_second (h.classMap_first.comp h cv)

end InternalInteger.HomFamily

namespace InternalModule.GraphModuleFunctor
variable (N : NaturalNumbers h) (E : GraphModuleFunctor h (InternalInteger.fields N))

theorem arrowTable_params {X Y : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) :
    h.ClassMap (fun p => E.arrowTable N (X p) (Y p)) := by
  unfold arrowTable
  apply Model.ClassMap.tables _ (classMap_graphHoms h cx cy)
  change h.ClassMap (fun p => E.map (X (h.first p)) (Y (h.first p)) (h.second (h.opair h.emptySet (h.second p))))
  simp only [h.second_pair]
  exact ((h.classMap_first.comp h cx).pair h ((h.classMap_first.comp h cy).pair h h.classMap_second)).comp h E.arrow_class

end InternalModule.GraphModuleFunctor
end
end Cotorsion.GBC
