import WvpCpc.GBC.CornerProjections
import WvpCpc.GBC.FiniteExceptions

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} (D : Charts (h := h) H I S) (F : Presheaf h) (k : Coefficients h) (z : M)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
noncomputable section

abbrev BasisVectorSpace (U : M) := Vector k (D.reducedBasis F z U)

theorem pushMap_self {U : M} (hu : r U (smallSubsets h H I)) (v : D.BasisVectorSpace F k z U) :
    D.pushMap F k z sub gH hu hu (fun _ m => m) v = v := by
  apply LinearMap.congr_fun ((coded_mapOfCode k _).ext k (coded_id k _) ?_) v
  intro x
  have e := (D.push_spec F k z sub gH hu hu (fun _ m => m)).2 _ x.2
  rw [D.point_self F sub hu ((D.mem_reducedBasis F).1 x.2).1,reducedDelta,if_neg ((D.mem_reducedBasis F).1 x.2).2] at e
  exact Subtype.ext e

theorem pushMap_comp {U V W : M} (mz : r z (F.obj H)) (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I))
    (hw : r W (smallSubsets h H I)) (uv : SubsetOf r U V) (vw : SubsetOf r V W) (v : D.BasisVectorSpace F k z W) :
    D.pushMap F k z sub gH hu hv uv (D.pushMap F k z sub gH hv hw vw v) =
      D.pushMap F k z sub gH hu hw (fun x mx => vw x (uv x mx)) v := by
  apply Subtype.ext
  exact (h.compose_value (D.push_spec F k z sub gH hv hw vw).1.func v.2).symm.trans
    (congrArg (fun f => h.value f v.1) (D.push_comp F k z sub gH mz hu hv hw uv vw))

/-- The translations after a choice of origins in the affine fibers. -/
structure Translations where
  shift : M → M → M
  shift_class : ∀ {i j : M → M}, h.ClassMap i → h.ClassMap j → h.ClassMap (fun p => shift (i p) (j p))
  mem : ∀ {i j}, r i (smallSubsets h H I) → r j (smallSubsets h H I) → SubsetOf r i j →
    r (shift i j) (coefficients k (D.reducedBasis F z i))
  self : ∀ {i}, r i (smallSubsets h H I) → shift i i = FreeModule.zero k (D.reducedBasis F z i)
  comp : ∀ {i j l}, r i (smallSubsets h H I) → r j (smallSubsets h H I) → r l (smallSubsets h H I) →
    SubsetOf r i j → SubsetOf r j l → shift i l =
      h.bin (FreeModule.add k (D.reducedBasis F z i)) (h.value (D.push F k z i j) (shift j l)) (shift i j)

namespace Translations
variable {D F k z} (T : D.Translations F k z)
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z

def vector {i j : M} (hi : r i J) (hj : r j J) (ij : SubsetOf r i j) : Vector k (B i) :=
  ⟨_,T.mem hi hj ij⟩

theorem vector_self {i : M} (hi : r i J) : T.vector hi hi (fun _ m => m) = 0 := Subtype.ext (T.self hi)

theorem vector_comp {i j l : M} (hi : r i J) (hj : r j J) (hl : r l J) (ij : SubsetOf r i j) (jl : SubsetOf r j l) :
    T.vector hi hl (fun x mx => jl x (ij x mx)) = D.pushMap F k z sub gH hi hj ij (T.vector hj hl jl) + T.vector hi hj ij :=
  Subtype.ext (T.comp hi hj hl ij jl)

private theorem fixed_class :
    {p | project k (B (h.second (h.first (h.first p)))) (D.pointFiber F z (h.first (h.first (h.first p)))
      (h.second (h.first (h.first p))) (h.second (h.first p))) (h.second p) = h.second p} ∈ classes := by
  let c := h.classMap_first.comp h h.classMap_first
  exact (D.mask_class F k z (c.comp h h.classMap_first) (c.comp h h.classMap_second)
    (h.classMap_first.comp h h.classMap_second) h.classMap_second).equalizer h h.classMap_second

def fixed (a b i : M) := h.classSection (fixed_class (D := D) (F := F) (k := k) (z := z))
  (h.opair (h.opair a i) b) (coefficients k (B i))

theorem fixed_map {a b i : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (ci : h.ClassMap i) :
    h.ClassMap (fun p => fixed (D := D) (F := F) (k := k) (z := z) (a p) (b p) (i p)) :=
  h.classMap_classSection _ ((ca.pair h ci).pair h cb) ((ci.comp h (D.reducedBasis_class F z)).comp h (carrier_class k.naturals k.fields))

theorem mem_fixed {a b i v : M} : r v (fixed (D := D) (F := F) (k := k) (z := z) a b i) ↔
    ∃ mv : r v (coefficients k (B i)), D.mask F k z a i b ⟨v,mv⟩ = ⟨v,mv⟩ := by
  simp only [fixed,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  exact ⟨fun ⟨m,e⟩ => ⟨m,Subtype.ext e⟩,fun ⟨m,e⟩ => ⟨m,congrArg Subtype.val e⟩⟩

def restrict (a b i j v : M) := h.bin (FreeModule.add k (B i)) (h.value (D.push F k z i j) v)
  (project k (B i) (D.pointFiber F z a i b) (T.shift i j))

theorem restrict_class {a b i j v : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b)
    (ci : h.ClassMap i) (cj : h.ClassMap j) (cv : h.ClassMap v) :
    h.ClassMap (fun p => T.restrict (a p) (b p) (i p) (j p) (v p)) :=
  (((ci.comp h (D.reducedBasis_class F z)).comp h (add_class k)).apply h ((D.push_class F k z ci cj).apply h cv)).apply h
    (D.mask_class F k z ca ci cb (T.shift_class ci cj))

def restriction {i j : M} (a b : M) (hi : r i J) (hj : r j J) (ij : SubsetOf r i j) (x : Vector k (B j)) :=
  D.pushMap F k z sub gH hi hj ij x + D.mask F k z a i b (T.vector hi hj ij)

theorem restriction_val {i j : M} (a b : M) (hi : r i J) (hj : r j J) (ij : SubsetOf r i j) (x : Vector k (B j)) :
    (T.restriction sub gH a b hi hj ij x).1 = T.restrict a b i j x.1 := rfl

def systems {a : M} (mz : r z (F.obj H)) (ha : r a J) :
    InverseSystems h (cone (h := h) J a) (B a) where
  obj := fixed (D := D) (F := F) (k := k) (z := z) a
  obj_class := fixed_map (h.classMap_const a)
  res := T.restrict a
  res_class := T.restrict_class (h.classMap_const a)
  mem b _ i mi j mj ij x mx := by
    obtain ⟨hi,ai⟩ := mem_cone.1 mi
    obtain ⟨hj,_⟩ := mem_cone.1 mj
    obtain ⟨m,e⟩ := mem_fixed.1 mx
    let v : Vector k (B j) := ⟨x,m⟩
    let w := T.restriction sub gH a b hi hj ij v
    refine mem_fixed.2 ⟨w.2,?_⟩
    change D.mask F k z a i b w = w
    simp only [w,restriction,map_add,D.mask_push F k z sub gH ha hi hj ai ij,project_idem,e,v]
  self b _ i mi x mx := by
    have hi := (mem_cone.1 mi).1
    obtain ⟨m,_⟩ := mem_fixed.1 mx
    apply congrArg Subtype.val (show T.restriction sub gH a b hi hi (fun _ m => m) ⟨x,m⟩ = ⟨x,m⟩ from ?_)
    rw [restriction,D.pushMap_self F k z sub gH hi,T.vector_self,map_zero,add_zero]
  comp b _ i mi j mj l ml ij jl x mx := by
    obtain ⟨hi,ai⟩ := mem_cone.1 mi
    obtain ⟨hj,_⟩ := mem_cone.1 mj
    obtain ⟨hl,_⟩ := mem_cone.1 ml
    obtain ⟨m,_⟩ := mem_fixed.1 mx
    let v : Vector k (B l) := ⟨x,m⟩
    apply congrArg Subtype.val (show T.restriction sub gH a b hi hj ij (T.restriction sub gH a b hj hl jl v) =
      T.restriction sub gH a b hi hl (fun x mx => jl x (ij x mx)) v from ?_)
    simp only [restriction,map_add,D.pushMap_comp F k z sub gH mz hi hj hl ij jl,T.vector_comp sub gH hi hj hl ij jl,
      D.mask_push F k z sub gH ha hi hj ai ij,add_assoc]

end Translations
end
end Cotorsion.GBC.BoundedGraph.Charts
