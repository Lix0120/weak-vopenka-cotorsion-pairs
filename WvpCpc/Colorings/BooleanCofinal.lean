import WvpCpc.Colorings.BooleanDescent
import WvpCpc.Colorings.Cover

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u
noncomputable section
variable {B D : Type u} [CompleteBooleanAlgebra B] [Preorder D] {κ : Cardinal.{u}}

theorem cofinal_member (cc : ChainCondition κ (Pos B × Pos B)) (hk : ℵ₀ ≤ κ)
    (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) {b : B} (hb : b ≠ ⊥) (H : ℕ → D → B)
    (cover : ∀ x, b ≤ ⨆ i, H i x) :
    ∃ n d, d ≤ b ∧ d ≠ ⊥ ∧ ∀ x, d ≤ ⨆ y : Ici x, H n y.val := by
  let p : Pos B := ⟨b,hb⟩
  let T (n : ℕ) (q : Iic p) (x : D) := q.val.val ≤ H n x
  have mono (n : ℕ) {s t : Iic p} {x : D} (ht : t ≤ s) (h : T n s x) : T n t x := (show t.val.val ≤ s.val.val from ht).trans h
  have hit (q : Iic p) (x : D) : ∃ r ≤ q, ∃ n, T n r x := by
    obtain ⟨n,hn⟩ := dense_iSup (fun n => H n x) ((show q.val.val ≤ b from q.prop).trans (cover x)) q.val.prop
    let s : Pos B := ⟨q.val.val ⊓ H n x,hn⟩
    let h : s ≤ q.val := (show s.val ≤ q.val.val from inf_le_left)
    exact ⟨⟨s,h.trans q.prop⟩,h,n,inf_le_right⟩
  obtain ⟨n,q,hq⟩ := cofinal_cover (cc.below_square p).of_square upper hk T mono hit
  refine ⟨n,q.val.val,q.prop,q.val.prop,fun x => (le_iff_dense _ _).2 ?_⟩
  intro d hd dn
  let r : Iic p := ⟨⟨d,dn⟩,show d ≤ b from hd.trans q.prop⟩
  obtain ⟨t,ht,y,hy,hyes⟩ := hq r (show r ≤ q from hd) x
  exact ⟨t.val.val,ht,t.val.prop,le_iSup_of_le (⟨y,hy⟩ : Ici x) hyes⟩

end
end Cotorsion.Colorings.BooleanNames
