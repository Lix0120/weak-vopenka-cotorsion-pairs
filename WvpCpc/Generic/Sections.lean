import WvpCpc.Generic.NoCollapse

namespace Cotorsion
open Cardinal Set Function
universe u
noncomputable section

namespace InverseSets
variable {D : Type u} [SemilatticeSup D] (U : InverseSets.{u,u} D) (P : PointedBasis.{u,u} D)

/-- A winning strategy gives a section when the collapse adds no family of nonbase
elements over its finite conditions. -/
theorem section_of_game (upper : ∀ s : Set D, #s ≤ ℵ₁ → ∃ d, ∀ j ∈ s, j ≤ d)
    {V : Type u} (request : V → D) (noThread : IsEmpty (P.CollapseThread request))
    (e : ∀ i, U.obj i ≃ P.Vec i)
    (coherent : ∀ {i j} (h : i ≤ j) (x y : U.obj j),
      e i (U.res h x) - e i (U.res h y) = P.push h (e j x - e j y)) :
    Nonempty U.Sections := by
  let shift {i j : D} (h : i ≤ j) := e i (U.res h ((e j).symm 0))
  have affine {i j : D} (h : i ≤ j) (x : U.obj j) : e i (U.res h x) = P.push h (e j x) + shift h := by
    apply sub_eq_iff_eq_add.mp
    simpa [shift] using coherent h x ((e j).symm 0)
  let T : P.Translations := {
    shift := shift
    shift_self := fun i => by simp [shift,U.res_self]
    shift_comp := fun h g => by dsimp [shift]; rw [← U.res_comp h g,affine h] }
  rcases T.section_or_collapse upper request with hs | ht
  · obtain ⟨s⟩ := hs
    exact ⟨fun i => (e i).symm (s.val i),fun i j h => (e i).injective (by
      rw [affine h,(e j).apply_symm_apply,(e i).apply_symm_apply]
      exact s.prop i j h)⟩
  · exact (noThread.false ht.some).elim

end InverseSets

namespace Generic.Tower
open OneRing
variable {S : Type u} {arity : S → ℕ}

theorem smallSets_upper (X : Type u) (s : Set (SmallSets ℵ₁ X)) (h : #s ≤ ℵ₁) :
    ∃ d : SmallSets ℵ₁ X, ∀ j ∈ s, j ≤ d := by
  let A := ⋃ j : s,j.val.val
  have bd : #A ≤ ℵ₁ := by
    have q := Cardinal.mk_iUnion_le_lift (fun j : s => j.val.val)
    simp only [lift_id] at q
    exact q.trans ((mul_le_mul' h (ciSup_le' fun j : s => j.val.prop)).trans_eq (mul_eq_self aleph0_lt_aleph_one.le))
  exact ⟨⟨A,bd⟩,fun j hj => subset_iUnion (fun j : s => j.val.val) ⟨j,hj⟩⟩

variable [Fact ((ℵ₀ : Cardinal.{u}) ≤ ℵ₁)] (T : Tower arity ℵ₁)

theorem section_of_coordinates (i j : Ordinal.{u}) (U : InverseSets.{u,u} (SmallSets ℵ₁ (T.obj j).Carrier))
    (e : ∀ s, U.obj s ≃ ((T.stageSets i j).pointedBasis (T.stageBase i j)).Vec s)
    (coherent : ∀ {s t} (h : s ≤ t) (x y : U.obj t),
      e s (U.res h x) - e s (U.res h y) =
        ((T.stageSets i j).pointedBasis (T.stageBase i j)).push h (e t x - e t y)) :
    Nonempty U.Sections :=
  U.section_of_game _ (smallSets_upper _) (T.request j) (T.noCollapse i j) e coherent

end Generic.Tower
end
end Cotorsion
