import WvpCpc.Ineffable.Decisions

namespace Cotorsion.Ineffable
open CategoryTheory Set Classical Ordinal
universe u
noncomputable section
abbrev atom (α ξ : O.{u}) := cut α {ξ}
abbrev emptySet (α : O.{u}) : SetAt α := ⟨∅,empty_subset _⟩
variable {θ α β : O.{u}} {U : O.{u} → Set O.{u}} {P : Type*} [Preorder P]
namespace Name
variable (n : Name P U θ β α)

def Bad (ξ : O.{u}) : Prop := ∃ p, ∃ b, n.sets p (atom β ξ) b ∧ ξ ∉ b.val

theorem bad_above (hθ : θ ≤ α) {ξ : O.{u}} (hb : n.Bad ξ) : θ < ξ := by
  by_contra h
  have hξ := le_of_not_gt h
  obtain ⟨p,b,he,hn⟩ := hb
  have hd : n.sets p (atom β ξ) (atom α ξ) := by
    simpa [Ineffable.constant] using n.constant p (.atom (nameIndex ⟨ξ,hξ⟩))
  exact hn ((n.sets_unique he hd).symm ▸ (show ξ ∈ (atom α ξ).val from ⟨mem_singleton _,hξ.trans hθ⟩))

theorem mem_iff_of_good {p : P} {B b} (hb : n.sets p B b) {ξ : O.{u}} (hgood : ¬ n.Bad ξ) :
    ξ ∈ b.val ↔ ξ ∈ B.val := by
  obtain ⟨q,hq,v,hv⟩ := n.sets_dense p (atom β ξ)
  have hξ : ξ ∈ v.val := not_not.mp (fun hn => hgood ⟨q,v,hv,hn⟩)
  have hm := n.intersect (n.mono hq hb) hv
  by_cases hB : ξ ∈ B.val
  · have he : cap B (atom β ξ) = atom β ξ := by
      apply Subtype.ext
      exact Set.inter_eq_right.mpr fun x hx => (Set.mem_singleton_iff.mp hx.1).symm ▸ hB
    rw [he] at hm
    have htarget := n.sets_unique hm hv
    exact iff_of_true ((show ξ ∈ (cap b v).val from htarget.symm ▸ hξ).1) hB
  · have he : cap B (atom β ξ) = emptySet β := by
      apply Subtype.ext
      exact Set.eq_empty_iff_forall_not_mem.mpr (fun x hx => hB ((Set.mem_singleton_iff.mp hx.2.1) ▸ hx.1))
    rw [he] at hm
    have hh : cap b v = emptySet α := n.sets_unique hm (n.constant q .empty)
    exact iff_of_false (fun hx => (show ξ ∈ (emptySet α).val from hh ▸ (show ξ ∈ (cap b v).val from ⟨hx,hξ⟩))) hB

theorem restrict_at {p : P} {S s} (hs : n.sets p S s) {κ : O.{u}} (below : ∀ ξ < κ, ¬ n.Bad ξ) :
    s.val ∩ Iio κ = S.val ∩ Iio κ := by
  ext ξ
  by_cases h : ξ < κ
  · simp only [mem_inter_iff,mem_Iio,h,and_true,n.mem_iff_of_good hs (below ξ h)]
  · simp [h]

theorem lists_at {p : P} {A a} (ha : n.lists p A a) {ξ : O.{u}} (hξ : ξ ≤ β)
    (good : ∀ η ≤ ξ, ¬ n.Bad η) : a.entry ξ = A.entry ξ := by
  let B : SetAt β := ⟨A.entry ξ,fun x hx => (A.below _ hx).le.trans hξ⟩
  obtain ⟨q,hq,b,hb⟩ := n.sets_dense p B
  have he := n.agreement (n.mono hq ha) hb
  have hv : ξ ∈ (eqSet A B).val := ⟨hξ,(Set.inter_eq_left.mpr (A.below ξ)).symm⟩
  have here := (n.mem_iff_of_good he (good ξ le_rfl)).mpr hv
  exact here.2.trans ((n.restrict_at hb (fun η hη => good η hη.le)).trans (Set.inter_eq_left.mpr (A.below ξ)))

theorem agrees_of_no_bad (hα : α ≤ β) (h : ∀ ξ ≤ α, ¬ n.Bad ξ) {p x y} (hd : n.decides p x y) :
    y = (restriction (θ := θ) U hα).toFun x := by
  have raw : n.holds p (code.symm x) (code.symm y) := by simpa [holds] using n.forces_of_decides hd
  suffices he : code.symm y = down α (code.symm x) by exact (code.apply_symm_apply y).symm.trans (congrArg code he)
  rcases hx : code.symm x with B|A <;> rw [hx] at raw
  · obtain ⟨q,hq,b,hb⟩ := n.sets_dense p B
    have hh := code.injective (n.forces_unique (n.mono hq raw) hb)
    rw [hh]
    apply congrArg Sum.inl
    apply Subtype.ext
    ext ξ
    by_cases hξ : ξ ≤ α
    · exact (n.mem_iff_of_good hb (h ξ hξ)).trans (mem_down B hξ).symm
    · exact iff_of_false (fun hx => hξ (b.prop hx)) (fun hx => hξ hx.2)
  · obtain ⟨q,hq,a,ha⟩ := n.lists_dense p A
    have hh := code.injective (n.forces_unique (n.mono hq raw) ha)
    rw [hh]
    apply congrArg Sum.inr
    apply ListAt.ext
    intro ξ
    by_cases hξ : ξ ≤ α
    · exact (n.lists_at ha (hξ.trans hα) (fun η he => h η (he.trans hξ))).trans (down_entry A hξ).symm
    · rw [a.above _ (lt_of_not_ge hξ),(downList α A).above _ (lt_of_not_ge hξ)]

theorem exists_critical (hα : α ≤ β) {p x y} (hd : n.decides p x y)
    (hn : y ≠ (restriction (θ := θ) U hα).toFun x) :
    ∃ κ ≤ α, n.Bad κ ∧ ∀ ξ < κ, ¬ n.Bad ξ := by
  have he : ∃ ξ ≤ α, n.Bad ξ := by
    by_contra he
    push_neg at he
    exact hn (n.agrees_of_no_bad hα he hd)
  let S := {ξ : O.{u} | ξ ≤ α ∧ n.Bad ξ}
  obtain ⟨ξ,hξ,hb⟩ := he
  obtain ⟨κ,hκ,hm⟩ := wellFounded_lt.has_min S ⟨ξ,hξ,hb⟩
  exact ⟨κ,hκ.1,hκ.2,fun η hη hbad => hm η ⟨hη.le.trans hκ.1,hbad⟩ hη⟩

end Name
end
end Cotorsion.Ineffable
