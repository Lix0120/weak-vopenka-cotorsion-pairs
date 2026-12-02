import WvpCpc.Precover.AffineLimit

namespace Cotorsion.InverseSets
universe u v w
noncomputable section
variable {D : Type u} [SemilatticeSup D] (U : InverseSets.{u,w} D) (P : PointedBasis.{u,v} D)

/-- The unique section in the claim of Theorem 2.1, in affine coordinates on each fiber. -/
theorem section_of_coordinates (hc : BoundedSubadditive D)
    (zero : ∀ s : P.linearSystem.Sections, ∀ i, s.val i = (0 : P.Vec i))
    (e : ∀ i, U.obj i ≃ P.Vec i)
    (coherent : ∀ {i j} (h : i ≤ j) (x y : U.obj j),
      e i (U.res h x) - e i (U.res h y) = P.push h (e j x - e j y)) :
    Nonempty (Unique U.Sections) := by
  let shift {i j : D} (h : i ≤ j) := e i (U.res h ((e j).symm 0))
  have affine {i j : D} (h : i ≤ j) (x : U.obj j) : e i (U.res h x) = P.push h (e j x) + shift h := by
    apply sub_eq_iff_eq_add.mp
    simpa [shift] using coherent h x ((e j).symm 0)
  let T : P.Translations := {
    shift := shift
    shift_self := fun i => by simp [shift,U.res_self]
    shift_comp := fun h g => by
      dsimp [shift]
      rw [← U.res_comp h g,affine h] }
  obtain ⟨s⟩ := T.section_of_affine hc zero
  let t : U.Sections := ⟨fun i => (e i).symm (s.val i),fun i j h => by
    apply (e i).injective
    rw [affine h,(e j).apply_symm_apply,(e i).apply_symm_apply]
    exact s.prop i j h⟩
  refine ⟨⟨⟨t⟩,fun r => Subtype.ext (funext fun i => (e i).injective (sub_eq_zero.mp ?_))⟩⟩
  let z : P.linearSystem.Sections := ⟨fun j => e j (r.val j) - e j (t.val j),fun j k h => by
    change P.push h (_ - _) = _ - _
    rw [← coherent h,r.prop j k h,t.prop j k h]⟩
  exact zero z i

end
end Cotorsion.InverseSets
