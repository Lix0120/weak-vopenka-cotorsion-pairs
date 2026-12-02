import WvpCpc.Generic.RelStages
import WvpCpc.Generic.Presentation

namespace Cotorsion.Generic.Tower
open CategoryTheory Cardinal Set Function OneRing
universe u
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] (T : Tower arity κ)

noncomputable def presentation (j : Ordinal.{u}) :
    Presentation (T.injections (T.obj j)) (SmallSets κ (T.obj j).Carrier) where
  rep := Stage.rep T j
  inc := Stage.embed T j
  transition := Stage.transition T j
  trans_id := Stage.transition_self T j
  trans_comp := Stage.transition_comp T j
  res_inc h := Subtype.ext (Stage.transition_embed T j h)
  factor {c} x := by
    let s : SmallSets κ (T.obj j).Carrier := ⟨range x.val.toFun,mk_range_le.trans (T.card_obj c)⟩
    exact ⟨s,Stage.factor T j x s Subset.rfl,Subtype.ext (Stage.factor_embed T j x s Subset.rfl)⟩
  unique_factor h := Stage.embed_cancel T j (congrArg Subtype.val h)

end Cotorsion.Generic.Tower
