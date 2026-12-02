import WvpCpc.Colorings.GroundClub
import WvpCpc.Colorings.HereditaryMembers

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames
universe u

theorem hereditaryModel_of_ISPAt {μ θ : Cardinal.{u}} (hm : ℵ₀ < μ) (reg : θ.IsRegular)
    (isp : ISPAt (⊤ : Prop) μ.ord) (d : HPoint θ) (F : List ZFSet.{u} → Set ZFSet.{u})
    (hF : ∀ l, (∀ x ∈ l, x ∈ hereditary θ) → small μ (F l) ∧ F l ⊆ hereditary θ) :
    ∃ N : Guessing (HPoint θ), d ∈ N.points ∧ #N.members < μ ∧
      (∀ b ∈ N.points, HPoint.members b ∈ N.sets) ∧
      (∀ a ∈ N.sets, ∀ b ∈ N.points, HPoint.cut reg a b ∈ N.points) ∧
      ∀ l : List (HPoint θ), (∀ x ∈ l, x ∈ N.points) → HPoint.val ⁻¹' F (l.map HPoint.val) ⊆ N.points := by
  let T := Tag Prop (HPoint θ)
  let read : T → HPoint θ := Sum.elim id (fun _ => d)
  let A : List T → Set T
    | [.inl b] => {.inr b.members}
    | [.inr a,.inl b] => {.inl (HPoint.cut reg a b)}
    | _ => ∅
  let L (l : List T) := l.map (HPoint.val ∘ read)
  let C (l : List T) : Set T := A l ∪ Sum.inl '' (HPoint.val ⁻¹' F (L l))
  have size (l) : #(C l) < μ := by
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt hm.le
    · change #(A l) < μ
      unfold A
      split <;> first | simpa using one_le_aleph0.trans_lt hm | simpa using aleph0_pos.trans hm
    · apply mk_image_le.trans_lt
      apply HPoint.small_preimage
      apply (hF (L l) _).1
      intro z hz
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      exact (read x).in_hereditary reg
  obtain ⟨N,hd,sm,cl⟩ := powerModel_of_ISPAt isp d C size
  refine ⟨N,hd,sm,?_,?_,?_⟩
  · intro b hb
    exact cl [.inl b] (by simpa using hb) (Or.inl rfl : Sum.inr b.members ∈ C [.inl b])
  · intro a ha b hb
    exact cl [.inr a,.inl b] (by simpa using And.intro ha hb)
      (Or.inl rfl : Sum.inl (HPoint.cut reg a b) ∈ C [.inr a,.inl b])
  · intro l hl x hx
    apply cl (l.map Sum.inl) _ (Or.inr ⟨x,_,rfl⟩ : Sum.inl x ∈ C (l.map Sum.inl))
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact hl w hw
    · exact (show L (l.map Sum.inl) = l.map HPoint.val by simp [L,List.map_map,read,Function.comp_def]) ▸ hx

end Cotorsion.Colorings
