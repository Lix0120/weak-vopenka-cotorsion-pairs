import WvpCpc.GBC.WinningLifts
import WvpCpc.GBC.AffineSection

namespace Cotorsion.GBC.BoundedGraph.Charts.Translations
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} {D : Charts (h := h) H I S} {F : Presheaf h} {k : Coefficients h} {z : M}
variable (T : D.Translations F k z) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (mz : r z (F.obj H))
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z
noncomputable section

def affineSystem : InverseSystems h J k.naturals.set where
  obj _ i := coefficients k (B i)
  obj_class _ ci := (ci.comp h (D.reducedBasis_class F z)).comp h (carrier_class k.naturals k.fields)
  res _ := T.affineValue
  res_class _ := T.affineValue_class
  mem _ _ _ hi _ hj ij x mx := (T.affineMap sub gH hi hj ij ⟨x,mx⟩).2
  self _ _ i hi x mx := congrArg Subtype.val (show T.affineMap sub gH hi hi (fun _ m => m) ⟨x,mx⟩ = ⟨x,mx⟩ from by
    rw [affineMap,D.pushMap_self F k z sub gH,T.vector_self,add_zero])
  comp _ _ i hi j hj l hl ij jl x mx := congrArg Subtype.val (show T.affineMap sub gH hi hj ij (T.affineMap sub gH hj hl jl ⟨x,mx⟩) =
      T.affineMap sub gH hi hl (fun t mt => jl t (ij t mt)) ⟨x,mx⟩ from by
    simp only [affineMap,map_add,D.pushMap_comp F k z sub gH mz hi hj hl ij jl,T.vector_comp sub gH hi hj hl ij jl,add_assoc])

include sub gH in
private theorem lift_error {i j x y c : M} (mi : r i J) (mj : r j J) (ij : SubsetOf r i j)
    (mx : r x (coefficients k (B j))) (my : r y (coefficients k (B j)))
    (mc : r c (errorSet (h:=h) (B i) (T.affineValue i j x) (T.affineValue i j y))) :
    ∃ d, r d (errorSet (h:=h) (B j) x y) ∧ D.point F i j d=c := by
  let v : Vector k (B j) := ⟨x,mx⟩
  let w : Vector k (B j) := ⟨y,my⟩
  let L := D.pushMap F k z sub gH mi mj ij
  have e : T.affineMap sub gH mi mj ij v - T.affineMap sub gH mi mj ij w = L (v-w) := by
    rw [affineMap,affineMap,add_sub_add_right_eq_sub,map_sub]
  have m : r c (support k (B i) (L (v-w)).1) := by
    rw [← e,support_sub]
    exact mc
  obtain ⟨d,md,cd⟩ := mem_support_linear k (D.push_spec F k z sub gH mi mj ij).1 (v-w) m
  have db := ((mem_support k).1 md).1
  have out := (mem_support k).1 cd
  rw [(D.push_spec F k z sub gH mi mj ij).2 d db] at out
  refine ⟨d,support_sub k v w ▸ md,?_⟩
  rcases D.point_reduced F sub gH mi mj ij db with base | red
  · exact (out.2 (by rw [reducedDelta,if_pos base]; exact constantMap_value h _ out.1)).elim
  · have ne := ((D.mem_reducedBasis F).1 red).2
    by_contra diff
    exact out.2 (by rw [reducedDelta,if_neg ne,basis_val k out.1,if_neg diff])

/-- In affine coordinates the disagreement set is the support of the difference.
Restriction of each nonzero coordinate lifts to a basis element. -/
def differenceSupports : (T.affineSystem sub gH mz).DifferenceSupports h.emptySet where
  basis := B
  support := fun i x y => errorSet (h:=h) (B i) x y
  point := D.point F
  support_class ci cx cy := errorSet_class (ci.comp h (D.reducedBasis_class F z)) cx cy
  point_class := D.point_class F
  subset _ _ _ _ m := (mem_errorSet.1 m).1
  nonempty := by
    intro i x y _ mx my ne
    by_contra! none
    apply ne
    apply h.function_ext (isFunction k.naturals k.fields mx) (isFunction k.naturals k.fields my)
    intro d md
    by_contra diff
    exact none d (mem_errorSet.2 ⟨md,diff⟩)
  self mi mc := D.point_self F sub mi ((D.mem_reducedBasis F).1 mc).1
  comp mi mj ml ij jl mc := D.point_comp F sub gH mi mj ml ij jl ((D.mem_reducedBasis F).1 mc).1
  lift mi mj ij mx my mc := T.lift_error sub gH mi mj ij mx my mc

/-- On all subsets of size at most ℵ₁, a section exists unless the nonbase
part of the presheaf has a thread in the collapse. -/
theorem affine_section_or_collapse (bound : I=k.naturals.omegaOne) (count : CardLE h k.carrier k.naturals.set) :
    (∃ f, (T.affineSystem sub gH mz).Section h.emptySet f) ∨
      Nonempty ((T.differenceSupports sub gH mz).CollapseThread k.naturals (h.first H)) := by
  let N := k.naturals
  have oi : OrdinalIn r I := bound ▸ N.omegaOne_ordinal
  have inf : SubsetOf r N.set I := bound ▸ N.omega_subset_omegaOne
  have small {V : M} (mv : r V J) := (mem_smallSubsets h).1 mv
  have union_mem (Z : M) (subZ : SubsetOf r Z J) (size : CardLE h Z N.omegaOne) : r (h.unionSet Z) J := by
    apply (mem_smallSubsets h).2
    refine ⟨fun x mx => ?_,?_⟩
    · obtain ⟨V,mV,mx⟩ := (h.mem_unionSet _ _).1 mx
      exact (small (subZ _ mV)).1 _ mx
    · have eqn : h.classImage h.classMap_id Z=Z := h.extensional _ _ (fun x => (h.mem_classImage _ _ _).trans (by simp))
      rw [← eqn]
      exact CardLE.indexed_union N h.classMap_id oi inf (bound ▸ size) (fun _ mv => (small (subZ _ mv)).2)
  apply (T.differenceSupports sub gH mz).section_or_collapse_of_errors k N.zero count (D.reducedBasis_class F z)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  · intro Z subZ size
    exact ⟨_,union_mem Z subZ size,fun i mi x mx => (h.mem_unionSet _ _).2 ⟨i,mi,mx⟩⟩
  · intro i mi v mv
    let j := h.unionPair i (h.upair v v)
    refine ⟨j,(mem_smallSubsets h).2 ⟨?_,CardLE.union_pair N oi inf (small mi).2
      (CardLE.singleton N inf v)⟩,fun _ m => h.mem_unionPair.2 (Or.inl m),h.mem_unionPair.2 (Or.inr (h.mem_upair.2 (Or.inl rfl)))⟩
    exact fun _ m => (h.mem_unionPair.1 m).elim (fun t => (small mi).1 _ t)
      (fun t => (or_self_iff.1 (h.mem_upair.1 t)) ▸ mv)

end
end Cotorsion.GBC.BoundedGraph.Charts.Translations
