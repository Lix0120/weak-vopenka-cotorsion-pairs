import WvpCpc.Ineffable.Stationary
import WvpCpc.Generic.HomName
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.Ineffable
open Ordinal Set Classical CategoryTheory
universe u
abbrev O := Ordinal.{u}
abbrev SetAt (α : O.{u}) := {s : Set O.{u} // s ⊆ Iic α}
structure ListAt (α : O.{u}) where
  entry : O.{u} → Set O.{u}
  below : ∀ ξ, entry ξ ⊆ Iio ξ
  above : ∀ ξ, α < ξ → entry ξ = ∅

@[ext] theorem ListAt.ext {α : O.{u}} {s t : ListAt α} (h : ∀ ξ, s.entry ξ = t.entry ξ) : s = t := by
  cases s; cases t; congr; exact funext h

noncomputable def indices (α : O.{u}) := Shrink.{u} (Iic α)
noncomputable def index {α : O.{u}} (v : indices α) : Iic α := (equivShrink _).symm v
noncomputable def nameIndex {α : O.{u}} (v : Iic α) : indices α := equivShrink _ v
@[simp] theorem index_name {α : O.{u}} (v : Iic α) : index (nameIndex v) = v := (equivShrink _).symm_apply_apply _

instance (α : O.{u}) : Small.{u} (SetAt α) := by
  let f (s : SetAt α) : Set (indices α) := fun v => (index v).val ∈ s.val
  apply small_of_injective (f := f)
  intro s t he
  apply Subtype.ext
  ext ξ
  by_cases h : ξ ≤ α
  · simpa [f,Set.mem_def] using Set.ext_iff.mp he (nameIndex ⟨ξ,h⟩)
  · exact iff_of_false (fun hv => h (s.prop hv)) (fun hv => h (t.prop hv))

instance (α : O.{u}) : Small.{u} (ListAt α) := by
  let f (A : ListAt α) : indices α → Set (indices α) := fun ξ η => (index η).val ∈ A.entry (index ξ).val
  apply small_of_injective (f := f)
  intro A B he
  apply ListAt.ext
  intro ξ
  by_cases h : ξ ≤ α
  · ext η
    by_cases hη : η < ξ
    · simpa [f,Set.mem_def] using Set.ext_iff.mp (congrFun he (nameIndex ⟨ξ,h⟩)) (nameIndex ⟨η,hη.le.trans h⟩)
    · exact iff_of_false (fun hm => hη (A.below ξ hm)) (fun hm => hη (B.below ξ hm))
  · rw [A.above _ (lt_of_not_ge h),B.above _ (lt_of_not_ge h)]

abbrev Raw (α : O.{u}) := SetAt α ⊕ ListAt α
noncomputable abbrev Code (α : O.{u}) := Shrink.{u} (Raw α)
noncomputable def code {α : O.{u}} : Raw α ≃ Code α := equivShrink _

def cap {α : O.{u}} (s t : SetAt α) : SetAt α := ⟨s.val ∩ t.val,fun _ h => s.prop h.1⟩
def compl {α : O.{u}} (s : SetAt α) : SetAt α := ⟨Iic α \ s.val,fun _ h => h.1⟩
def cut (α : O.{u}) (s : Set O.{u}) : SetAt α := ⟨s ∩ Iic α,fun _ h => h.2⟩
def atList (α : O.{u}) (U : O.{u} → Set O.{u}) : ListAt α where
  entry ξ := if ξ ≤ α then U ξ ∩ Iio ξ else ∅
  below ξ := by dsimp; split_ifs; exact inter_subset_right; exact empty_subset _
  above ξ h := if_neg (not_le_of_gt h)

def emptyList (α : O.{u}) : ListAt α := ⟨fun _ => ∅,fun _ => empty_subset _,fun _ _ => rfl⟩
def eqSet {α : O.{u}} (A : ListAt α) (B : SetAt α) : SetAt α :=
  ⟨{ξ | ξ ≤ α ∧ A.entry ξ = B.val ∩ Iio ξ},fun _ h => h.1⟩
def downSet (α : O.{u}) {β : O.{u}} (s : SetAt β) := cut α s.val
def downList (α : O.{u}) {β : O.{u}} (A : ListAt β) : ListAt α := atList α A.entry
def down (α : O.{u}) {β : O.{u}} : Raw β → Raw α := Sum.map (downSet α) (downList α)

theorem mem_down {α β : O.{u}} (s : SetAt β) {ξ : O.{u}} (h : ξ ≤ α) :
    ξ ∈ (downSet α s).val ↔ ξ ∈ s.val := ⟨And.left,fun hs => ⟨hs,h⟩⟩
theorem down_entry {α β : O.{u}} (A : ListAt β) {ξ : O.{u}} (h : ξ ≤ α) :
    (downList α A).entry ξ = A.entry ξ := by simp [downList,atList,h,Set.inter_eq_left.mpr (A.below ξ)]
theorem down_eqSet {α β : O.{u}} (h : α ≤ β) (A : ListAt β) (B : SetAt β) :
    downSet α (eqSet A B) = eqSet (downList α A) (downSet α B) := by
  apply Subtype.ext
  ext ξ
  by_cases hv : ξ ≤ α
  · have cutEq : (downSet α B).val ∩ Iio ξ = B.val ∩ Iio ξ := by
      ext η
      constructor
      · exact fun q => ⟨q.1.1,q.2⟩
      · exact fun q => ⟨⟨q.1,(le_of_lt q.2).trans hv⟩,q.2⟩
    change ((ξ ≤ β ∧ A.entry ξ = B.val ∩ Iio ξ) ∧ ξ ≤ α) ↔ ξ ≤ α ∧ (downList α A).entry ξ = (downSet α B).val ∩ Iio ξ
    simp [hv,hv.trans h,down_entry A hv,cutEq]
  · simp [downSet,cut,eqSet,hv]

end Cotorsion.Ineffable
