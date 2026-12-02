import WvpCpc.Colorings.Descent
import WvpCpc.Colorings.BooleanNames

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal Cotorsion.Forcing
universe u

theorem square_regularOpen {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (cc : ChainCondition κ (P × P)) :
    ChainCondition κ (Pos (RegularOpen P) × Pos (RegularOpen P)) := by
  classical
  let pick (b : Pos (RegularOpen P)) : P := Classical.choose (show ∃ p : P, p ∈ b.val.val from by
    by_contra! hn
    apply b.prop
    apply Subtype.ext
    exact SetLike.ext fun p => ⟨fun hp => (hn _ hp).elim,False.elim⟩)
  have pick_mem (b : Pos (RegularOpen P)) : pick b ∈ b.val.val := Classical.choose_spec _
  have joint (a b : Pos (RegularOpen P)) (p : P) (pa : p ≤ pick a) (pb : p ≤ pick b) :
      ∃ v : Pos (RegularOpen P), v ≤ a ∧ v ≤ b := by
    have h : a.val ⊓ b.val ≠ ⊥ := by
      have hp : p ∈ (a.val ⊓ b.val).val := ⟨a.val.val.lower pa (pick_mem a),b.val.val.lower pb (pick_mem b)⟩
      intro e
      rw [e] at hp
      exact hp
    exact ⟨⟨_,h⟩,show a.val ⊓ b.val ≤ a.val from inf_le_left,show a.val ⊓ b.val ≤ b.val from inf_le_right⟩
  intro a ha
  let g (z : a) := (pick z.val.1,pick z.val.2)
  have inc {i j : a} (hij : i ≠ j) : Incompatible (g i) (g j) := by
    rintro ⟨p,pi,pj⟩
    obtain ⟨v,vi,vj⟩ := joint i.val.1 j.val.1 p.1 pi.1 pj.1
    obtain ⟨w,wi,wj⟩ := joint i.val.2 j.val.2 p.2 pi.2 pj.2
    exact ha i.prop j.prop (fun e => hij (Subtype.ext e)) ⟨(v,w),⟨vi,wi⟩,⟨vj,wj⟩⟩
  have inj : Function.Injective g := fun i j h => Classical.byContradiction (fun hh =>
    inc hh ⟨g i,le_rfl,h.le⟩)
  rw [← Cardinal.mk_range_eq g inj]
  apply cc
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
  exact inc (fun h => hn (congrArg g h))

end Cotorsion.Colorings.BooleanNames
