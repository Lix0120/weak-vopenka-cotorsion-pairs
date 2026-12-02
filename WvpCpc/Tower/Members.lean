import WvpCpc.Tower.CountableImages

namespace Cotorsion.InverseSystem.Material
universe u

noncomputable abbrev Members (X : ZFSet.{u}) := Shrink.{u} X.toSet

noncomputable def memberVal (X : ZFSet.{u}) : Members X ↪ ZFSet.{u} :=
  (equivShrink X.toSet).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem memberVal_mem (X : ZFSet.{u}) (a : Members X) : memberVal X a ∈ X :=
  ((equivShrink _).symm a).prop

theorem exists_memberVal {X x : ZFSet.{u}} (hx : x ∈ X) : ∃ a : Members X, memberVal X a = x :=
  ⟨equivShrink X.toSet ⟨x,hx⟩,congrArg Subtype.val ((equivShrink _).symm_apply_apply _)⟩

end Cotorsion.InverseSystem.Material
