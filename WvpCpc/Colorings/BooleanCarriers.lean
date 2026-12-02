import WvpCpc.Colorings.BooleanNames

namespace Cotorsion.Colorings.BooleanNames
open Set
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u}

/-- A set of possible elements with Boolean membership and equality. -/
structure Carrier (B : Type v) [CompleteBooleanAlgebra B] (D : Type u) where
  mem : D → B
  eq : D → D → B
  refl : ∀ x, mem x ≤ eq x x
  symm : ∀ x y, eq x y = eq y x
  trans : ∀ x y z, eq x y ⊓ eq y z ≤ eq x z

namespace Carrier
variable (S : Carrier B D)

/-- The least ground index for each element, where equality is forced. -/
def representatives (x : D) : B :=
  S.mem x ⊓ (⨆ y : {a // WellOrderingRel a x}, S.mem y.val ⊓ S.eq y.val x)ᶜ

theorem representatives_le (x : D) : S.representatives x ≤ S.mem x := inf_le_left

theorem representatives_disjoint {x y : D} (hne : x ≠ y) :
    S.representatives x ⊓ S.representatives y ⊓ S.eq x y = ⊥ := by
  have h (x y : D) (hxy : WellOrderingRel x y) : S.representatives x ⊓ S.representatives y ⊓ S.eq x y ≤ ⊥ := by
    let T := ⨆ z : {a // WellOrderingRel a y}, S.mem z.val ⊓ S.eq z.val y
    have hT : S.representatives x ⊓ S.representatives y ⊓ S.eq x y ≤ T :=
      (le_inf (inf_le_left.trans (inf_le_left.trans (S.representatives_le x))) inf_le_right).trans
        (le_iSup (fun z : {a // WellOrderingRel a y} => S.mem z.val ⊓ S.eq z.val y) ⟨x,hxy⟩)
    have hc : S.representatives x ⊓ S.representatives y ⊓ S.eq x y ≤ Tᶜ := inf_le_left.trans (inf_le_right.trans inf_le_right)
    simpa using le_inf hT hc
  rcases trichotomous_of WellOrderingRel x y with hl|he|hr
  · exact bot_unique (h _ _ hl)
  · exact (hne he).elim
  · simpa only [inf_comm (S.representatives y),S.symm y x] using bot_unique (h _ _ hr)

theorem representatives_cover (x : D) : S.mem x ≤ ⨆ y, S.representatives y ⊓ S.eq y x := by
  induction x using (IsWellFounded.wf (α := D) (r := WellOrderingRel)).induction with
  | h x ih =>
    let T := ⨆ y : {a // WellOrderingRel a x}, S.mem y.val ⊓ S.eq y.val x
    let V := ⨆ y, S.representatives y ⊓ S.eq y x
    have hT : T ≤ V := by
      apply iSup_le
      intro y
      apply (inf_le_inf_right _ (ih y.val y.prop)).trans
      rw [iSup_inf_eq]
      apply iSup_le
      intro z
      apply le_iSup_of_le z
      exact le_inf (inf_le_left.trans inf_le_left) ((inf_le_inf_right _ inf_le_right).trans (S.trans z y.val x))
    have hr : S.representatives x ≤ V := le_iSup_of_le x (le_inf le_rfl ((S.representatives_le x).trans (S.refl x)))
    exact (show S.mem x ≤ T ⊔ S.representatives x from by
      change S.mem x ≤ T ⊔ (S.mem x ⊓ Tᶜ)
      rw [sup_inf_left,sup_compl_eq_top,inf_top_eq]
      exact le_sup_right).trans (sup_le hT hr)

def subset (U : D → B) : Carrier B D := by
  classical
  exact { mem := U
          eq := fun x y => if x = y then ⊤ else ⊥
          refl := fun x => by simp
          symm := fun x y => by simp [eq_comm]
          trans := fun x y z => by by_cases h : x = y <;> simp [h] }

theorem representatives_subset (U : D → B) : (subset U).representatives = U := by
  classical
  funext x
  have h (y : {a // WellOrderingRel a x}) : y.val ≠ x := fun e => irrefl_of WellOrderingRel x (by simpa only [e] using y.prop)
  simp [representatives,subset,h]

end Carrier
end
end Cotorsion.Colorings.BooleanNames
