import WvpCpc.GBC.RelationalCoordinateMaps

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {A : L.GenericReverseSystem} {κ : M}
variable (D : A.ChartAt κ) (F : L.Presheaf) (k : Coefficients h) (z : M)
noncomputable section

def pushMap {U V : M} (hu : r U D.stages) (hv : r V D.stages) (uv : SubsetOf r U V) :=
  mapOfCode k (D.push_spec F k z hu hv uv).1

abbrev BasisVectorSpace (U : M) := Vector k (D.reducedBasis F z U)

theorem pushMap_self {U : M} (hu : r U (D.stages)) (v : D.BasisVectorSpace F k z U) :
    D.pushMap F k z hu hu (fun _ m => m) v = v := by
  apply LinearMap.congr_fun ((coded_mapOfCode k _).ext k (coded_id k _) ?_) v
  intro x
  have e := (D.push_spec F k z hu hu (fun _ m => m)).2 _ x.2
  rw [D.point_self F hu ((D.mem_reducedBasis F).1 x.2).1,reducedDelta,if_neg ((D.mem_reducedBasis F).1 x.2).2] at e
  exact Subtype.ext e

theorem pushMap_comp {U V W : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (hv : r V (D.stages))
    (hw : r W (D.stages)) (uv : SubsetOf r U V) (vw : SubsetOf r V W) (v : D.BasisVectorSpace F k z W) :
    D.pushMap F k z hu hv uv (D.pushMap F k z hv hw vw v) =
      D.pushMap F k z hu hw (fun x mx => vw x (uv x mx)) v := by
  apply Subtype.ext
  exact (h.compose_value (D.push_spec F k z hv hw vw).1.func v.2).symm.trans
    (congrArg (fun f => h.value f v.1) (D.push_comp F k z mz hu hv hw uv vw))

/-- The translations after a choice of origins in the affine fibers. -/
structure Translations where
  shift : M → M → M
  shift_class : ∀ {i j : M → M}, h.ClassMap i → h.ClassMap j → h.ClassMap (fun p => shift (i p) (j p))
  mem : ∀ {i j}, r i (D.stages) → r j (D.stages) → SubsetOf r i j →
    r (shift i j) (coefficients k (D.reducedBasis F z i))
  self : ∀ {i}, r i (D.stages) → shift i i = FreeModule.zero k (D.reducedBasis F z i)
  comp : ∀ {i j l}, r i (D.stages) → r j (D.stages) → r l (D.stages) →
    SubsetOf r i j → SubsetOf r j l → shift i l =
      h.bin (FreeModule.add k (D.reducedBasis F z i)) (h.value (D.push F k z i j) (shift j l)) (shift i j)

namespace Translations
variable {D F k z} (T : D.Translations F k z)
local notation "J" => D.stages
local notation "B" => D.reducedBasis F z

def vector {i j : M} (hi : r i J) (hj : r j J) (ij : SubsetOf r i j) : Vector k (B i) :=
  ⟨_,T.mem hi hj ij⟩

theorem vector_self {i : M} (hi : r i J) : T.vector hi hi (fun _ m => m) = 0 := Subtype.ext (T.self hi)

theorem vector_comp {i j l : M} (hi : r i J) (hj : r j J) (hl : r l J) (ij : SubsetOf r i j) (jl : SubsetOf r j l) :
    T.vector hi hl (fun x mx => jl x (ij x mx)) = D.pushMap F k z hi hj ij (T.vector hj hl jl) + T.vector hi hj ij :=
  Subtype.ext (T.comp hi hj hl ij jl)

def affineValue (i j x : M) := h.bin (FreeModule.add k (B i)) (h.value (D.push F k z i j) x) (T.shift i j)

theorem affineValue_class {i j x : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) (cx : h.ClassMap x) :
    h.ClassMap (fun p => T.affineValue (i p) (j p) (x p)) :=
  (((ci.comp h (D.reducedBasis_class F z)).comp h (add_class k)).apply h ((D.push_class F k z ci cj).apply h cx)).apply h (T.shift_class ci cj)


def affineMap {i j : M} (mi : r i D.stages) (mj : r j D.stages) (ij : SubsetOf r i j) (v : D.BasisVectorSpace F k z j) :=
  D.pushMap F k z mi mj ij v + T.vector mi mj ij
end Translations
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
