import WvpCpc.GBC.RelationalChartAt
import WvpCpc.GBC.FreeLinearFamilies

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf) (k : Coefficients h) (z : M)
noncomputable section
open scoped Classical

def deltaAt (U x : M) := FreeModule.basis k (F.basis D.C.objects) (h.opair (D.rep U) x)

theorem deltaAt_class {U x : M → M} (cu : h.ClassMap U) (cx : h.ClassMap x) :
    h.ClassMap (fun t => D.deltaAt F k (U t) (x t)) :=
  basis_class k (h.classMap_const _) ((cu.comp h D.rep_class).pair h cx)

theorem deltaAt_mem {U x : M} (hu : r U (D.stages)) (mx : r x (F.obj (D.rep U))) :
    r (D.deltaAt F k U x) (coefficients k (F.basis D.C.objects)) := basis_mem k (F.mem_basis.2 ⟨_,(D.spec hu).member,x,mx,rfl⟩)

def deltaVector {U x : M} (hu : r U (D.stages)) (mx : r x (F.obj (D.rep U))) : Vector k (F.basis D.C.objects) :=
  ⟨D.deltaAt F k U x,D.deltaAt_mem F k hu mx⟩

private def difference (t : M) := subValue k (F.basis D.C.objects) (D.deltaAt F k (h.first t) (h.second t))
  (D.deltaAt F k (h.first t) (D.baseValue F z (h.first t)))

private theorem difference_class : h.ClassMap (D.difference F k z) := subValue_class k (h.classMap_const _)
  (D.deltaAt_class F k h.classMap_first h.classMap_second) (D.deltaAt_class F k h.classMap_first (h.classMap_first.comp h (D.baseValue_class F z)))

def fromCoordinates := liftFamily k (D.reducedBasis F z) (fun _ => F.basis D.C.objects) (D.difference_class F k z)

theorem fromCoordinates_class : h.ClassMap (D.fromCoordinates F k z) :=
  liftFamily_class k (D.reducedBasis_class F z) (h.classMap_const _) (D.difference_class F k z)

def reducedDelta (U x : M) := if x=D.baseValue F z U then FreeModule.zero k (D.reducedBasis F z U) else FreeModule.basis k (D.reducedBasis F z U) x

theorem reducedDelta_class {U x : M → M} (cU : h.ClassMap U) (cx : h.ClassMap x) : h.ClassMap (fun p => D.reducedDelta F k z (U p) (x p)) :=
  Model.ClassMap.ite h (cx.equalizer h (cU.comp h (D.baseValue_class F z))) ((cU.comp h (D.reducedBasis_class F z)).comp h (zero_class k))
    (basis_class k (cU.comp h (D.reducedBasis_class F z)) cx)

theorem reducedDelta_mem {U x : M} (mx : r x (F.obj (D.rep U))) :
    r (D.reducedDelta F k z U x) (coefficients k (D.reducedBasis F z U)) := by
  by_cases e : x=D.baseValue F z U
  · rw [reducedDelta,if_pos e]
    exact zero_mem k _
  · rw [reducedDelta,if_neg e]
    exact basis_mem k ((D.mem_reducedBasis F).2 ⟨mx,e⟩)

private def dropValue (t : M) := if h.first (h.second t)=D.rep (h.first t) then
  D.reducedDelta F k z (h.first t) (h.second (h.second t)) else FreeModule.zero k (D.reducedBasis F z (h.first t))

private theorem dropValue_class : h.ClassMap (D.dropValue F k z) :=
  Model.ClassMap.ite h ((h.classMap_second.comp h h.classMap_first).equalizer h (h.classMap_first.comp h D.rep_class))
    (D.reducedDelta_class F k z h.classMap_first (h.classMap_second.comp h h.classMap_second))
    ((h.classMap_first.comp h (D.reducedBasis_class F z)).comp h (zero_class k))

def toCoordinates := liftFamily k (fun _ => F.basis D.C.objects) (D.reducedBasis F z) (D.dropValue_class F k z)

theorem toCoordinates_class : h.ClassMap (D.toCoordinates F k z) :=
  liftFamily_class k (h.classMap_const _) (D.reducedBasis_class F z) (D.dropValue_class F k z)

theorem fromCoordinates_spec (mz : r z (F.obj D.H)) {U : M} (hu : r U (D.stages)) :
    Linear h k.carrier (fields k (D.reducedBasis F z U)) (fields k (F.basis D.C.objects)) (D.fromCoordinates F k z U) ∧
    ∀ x, (mx : r x (D.reducedBasis F z U)) → h.value (D.fromCoordinates F k z U) (FreeModule.basis k (D.reducedBasis F z U) x)=
      (D.deltaVector F k hu ((D.mem_reducedBasis F).1 mx).1 - D.deltaVector F k hu (D.baseValue_mem F mz hu)).1 := by
  have basis (x : M) (mx : r x (D.reducedBasis F z U)) : D.difference F k z (h.opair U x) =
      (D.deltaVector F k hu ((D.mem_reducedBasis F).1 mx).1 - D.deltaVector F k hu (D.baseValue_mem F mz hu)).1 := by
    simp only [difference,h.first_pair,h.second_pair]
    exact subValue_eq k (D.deltaVector F k hu ((D.mem_reducedBasis F).1 mx).1) (D.deltaVector F k hu (D.baseValue_mem F mz hu))
  have valid (x : M) (mx : r x (D.reducedBasis F z U)) :
      r (D.difference F k z (h.opair U x)) (coefficients k (F.basis D.C.objects)) := (basis x mx).symm ▸
        (D.deltaVector F k hu ((D.mem_reducedBasis F).1 mx).1 - D.deltaVector F k hu (D.baseValue_mem F mz hu)).2
  have g := liftFamily_spec k (J:=fun _ => F.basis D.C.objects) (D.difference_class F k z) valid
  exact ⟨g.1,fun x mx => (g.2 x mx).trans (basis x mx)⟩

theorem toCoordinates_spec (U : M) : Linear h k.carrier (fields k (F.basis D.C.objects)) (fields k (D.reducedBasis F z U)) (D.toCoordinates F k z U) ∧
    ∀ C, r C D.C.objects → ∀ x, r x (F.obj C) → h.value (D.toCoordinates F k z U) (FreeModule.basis k (F.basis D.C.objects) (h.opair C x))=
      if C=D.rep U then D.reducedDelta F k z U x else FreeModule.zero k (D.reducedBasis F z U) := by
  have onPair (C x : M) : D.dropValue F k z (h.opair U (h.opair C x)) = (if C=D.rep U then D.reducedDelta F k z U x else FreeModule.zero k (D.reducedBasis F z U)) := by
    simp [dropValue]
  have valid (a : M) (ma : r a (F.basis D.C.objects)) : r (D.dropValue F k z (h.opair U a)) (coefficients k (D.reducedBasis F z U)) := by
    obtain ⟨C,_,x,mx,rfl⟩ := F.mem_basis.1 ma
    rw [onPair]
    split_ifs with eqn
    · exact D.reducedDelta_mem F k z (eqn ▸ mx)
    · exact zero_mem k _
  have g := liftFamily_spec k (I:=fun _ => F.basis D.C.objects) (J:=D.reducedBasis F z) (D.dropValue_class F k z) valid
  exact ⟨g.1,fun C mC x mx => (g.2 _ (F.mem_basis.2 ⟨C,mC,x,mx,rfl⟩)).trans (onPair C x)⟩

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
