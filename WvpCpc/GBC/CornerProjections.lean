import WvpCpc.GBC.CornerRestriction
import WvpCpc.GBC.CoefficientProjection

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h := h) H I S) (F : Presheaf h) (k : Coefficients h) (z : M)
noncomputable section

private theorem pointEq_class :
    {p | D.point F (h.first (h.first (h.first p))) (h.second (h.first (h.first p))) (h.second p) = h.second (h.first p)} ∈ classes := by
  let ca := h.classMap_first.comp h h.classMap_first
  exact (D.point_class F (ca.comp h h.classMap_first) (ca.comp h h.classMap_second) h.classMap_second).equalizer h
    (h.classMap_first.comp h h.classMap_second)

/-- The basis elements over b under restriction to A. -/
def pointFiber (A U b : M) :=
  h.classSection (D.pointEq_class F) (h.opair (h.opair A U) b) (D.reducedBasis F z U)

theorem pointFiber_class {A U b : M → M} (cA : h.ClassMap A) (cU : h.ClassMap U) (cb : h.ClassMap b) :
    h.ClassMap (fun p => D.pointFiber F z (A p) (U p) (b p)) :=
  h.classMap_classSection _ ((cA.pair h cU).pair h cb) (cU.comp h (D.reducedBasis_class F z))

theorem mem_pointFiber {A U b x : M} : r x (D.pointFiber F z A U b) ↔
    r x (D.reducedBasis F z U) ∧ D.point F A U x = b := by
  simp only [pointFiber,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

abbrev mask (A U b : M) := projectLinear k (D.reducedBasis F z U) (D.pointFiber F z A U b)

theorem mask_class {A U b v : M → M} (cA : h.ClassMap A) (cU : h.ClassMap U) (cb : h.ClassMap b) (cv : h.ClassMap v) :
    h.ClassMap (fun p => project k (D.reducedBasis F z (U p)) (D.pointFiber F z (A p) (U p) (b p)) (v p)) :=
  project_class k (cU.comp h (D.reducedBasis_class F z)) (D.pointFiber_class F z cA cU cb) cv

variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)

def pushMap {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :=
  mapOfCode k (D.push_spec F k z sub gH hu hv uv).1

theorem mask_push {A U V b : M} (ha : r A (smallSubsets h H I)) (hu : r U (smallSubsets h H I))
    (hv : r V (smallSubsets h H I)) (au : SubsetOf r A U) (uv : SubsetOf r U V) (v : Vector k (D.reducedBasis F z V)) :
    D.mask F k z A U b (D.pushMap F k z sub gH hu hv uv v) =
      D.pushMap F k z sub gH hu hv uv (D.mask F k z A V b v) := by
  apply project_commutes k (coded_mapOfCode k _) _ v
  intro x
  have gen := (D.push_spec F k z sub gH hu hv uv).2 _ x.2
  rcases D.point_reduced F sub gH hu hv uv x.2 with e | m
  · left
    exact Subtype.ext (gen.trans (if_pos e))
  · let y : Point (r := r) (D.reducedBasis F z U) := ⟨_,m⟩
    refine Or.inr ⟨y,Subtype.ext (gen.trans (if_neg ((D.mem_reducedBasis F).1 m).2)),?_⟩
    simp only [D.mem_pointFiber F,x.2,y,m,true_and,D.point_comp F sub gH ha hu hv au uv ((D.mem_reducedBasis F).1 x.2).1]

include sub gH in
theorem mask_nested {A U V b c : M} (ha : r A (smallSubsets h H I)) (hu : r U (smallSubsets h H I))
    (hv : r V (smallSubsets h H I)) (au : SubsetOf r A U) (uv : SubsetOf r U V) (eq : D.point F A U c = b)
    (v : Vector k (D.reducedBasis F z V)) :
    D.mask F k z U V c (D.mask F k z A V b v) = D.mask F k z U V c v := by
  apply project_nested k _ v
  intro x mx hx
  refine (D.mem_pointFiber F z).2 ⟨mx,?_⟩
  rw [← D.point_comp F sub gH ha hu hv au uv ((D.mem_reducedBasis F).1 mx).1,((D.mem_pointFiber F z).1 hx).2,eq]

include sub in
theorem mask_self_coeff {A : M} (ha : r A (smallSubsets h H I)) (b : Point (r := r) (D.reducedBasis F z A))
    (v : Vector k (D.reducedBasis F z A)) : coeff k (D.mask F k z A A b.1 v) b = coeff k v b := by
  rw [mask,coeff_project,if_pos ((D.mem_pointFiber F z).2 ⟨b.2,D.point_self F sub ha ((D.mem_reducedBasis F).1 b.2).1⟩)]

/-- Every set of indices with nonzero projections has internal finite cardinality. -/
theorem finite_masks {A U E : M} (v : Vector k (D.reducedBasis F z U))
    (nz : ∀ b, r b E → D.mask F k z A U b v ≠ 0) : ∃ n, k.naturals.HasSize E n := by
  obtain ⟨nmem,w,_,onto⟩ := support_hasSize k v.2
  have cp := D.point_class F (h.classMap_const A) (h.classMap_const U) ((h.classMap_const w).apply h h.classMap_id)
  obtain ⟨Y,f,ff,val,_⟩ := cp.onSet h (k.naturals.finiteCard (support k (D.reducedBasis F z U) v.1))
  refine ⟨_,k.naturals.hasSize_of_subset_word (k.naturals.mem_words.2 ⟨_,nmem,ff⟩) ?_⟩
  intro b mb
  have ne := nz b mb
  obtain ⟨x,mx,bx⟩ : ∃ x, r x (support k _ v.1) ∧ r x (D.pointFiber F z A U b) := by
    by_contra! none
    exact ne ((project_eq_zero_iff k v).2 none)
  obtain ⟨i,mi,ei⟩ := onto.onto _ mx
  exact (word_range ff).2 ⟨i,mi,(val i mi).trans ((congrArg (D.point F A U) ei).trans ((D.mem_pointFiber F z).1 bx).2)⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
