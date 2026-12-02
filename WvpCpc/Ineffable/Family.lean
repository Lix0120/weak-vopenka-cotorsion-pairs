import WvpCpc.Ineffable.Critical

namespace Cotorsion.Ineffable
open Set Ordinal Classical
universe u
noncomputable section
variable {θ α β κ : O.{u}} {U : O.{u} → Set O.{u}} {P : Type*} [Preorder P]
namespace Name
variable {n : Name P U θ β α}

theorem cut_val {S : Set O.{u}} (h : S ⊆ Iic β) : (cut β S).val = S := inter_eq_left.mpr h

theorem cut_cap (β : O.{u}) (S T : Set O.{u}) : cut β (S ∩ T) = cap (cut β S) (cut β T) := by
  apply Subtype.ext
  ext x
  change (x ∈ S ∧ x ∈ T) ∧ x ≤ β ↔ (x ∈ S ∧ x ≤ β) ∧ x ∈ T ∧ x ≤ β
  tauto

theorem cut_diff (β : O.{u}) (S T : Set O.{u}) : cut β (S \ T) = cap (cut β S) (compl (cut β T)) := by
  apply Subtype.ext
  ext x
  change (x ∈ S ∧ x ∉ T) ∧ x ≤ β ↔ (x ∈ S ∧ x ≤ β) ∧ x ≤ β ∧ ¬ (x ∈ T ∧ x ≤ β)
  tauto

theorem eqSet_atom {η : O.{u}} (hη : η ≤ β) : eqSet (emptyList β) (atom β η) = cut β (Iic η) := by
  apply Subtype.ext
  ext x
  change (x ≤ β ∧ ∅ = ({η} ∩ Iic β) ∩ Iio x) ↔ x ≤ η ∧ x ≤ β
  by_cases hx : x ≤ η
  · have he : ({η} ∩ Iic β) ∩ Iio x = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (by
      rintro y ⟨⟨hy,_⟩,hy'⟩
      exact (not_lt_of_ge hx) ((Set.mem_singleton_iff.mp hy) ▸ hy'))
    simp [he,hx,hx.trans hη]
  · have he : η ∈ ({η} ∩ Iic β) ∩ Iio x := ⟨⟨mem_singleton _,hη⟩,lt_of_not_ge hx⟩
    have ne := Set.nonempty_iff_ne_empty.mp ⟨η,he⟩
    simp [hx,Ne.symm ne]

structure Critical (n : Name P U θ β α) (κ : O.{u}) where
  le_source : α ≤ β
  le_target : κ ≤ α
  fixed : ∀ ξ < κ, ¬ n.Bad ξ
  condition : P
  value : SetAt α
  atom_value : n.sets condition (atom β κ) value
  omitted : κ ∉ value.val

namespace Critical
variable (d : Critical n κ)
def positive (S : Set O.{u}) : Prop :=
  ∃ q ≤ d.condition, ∃ b, n.sets q (cut β S) b ∧ κ ∈ b.val

def family : Set (Set O.{u}) := {S | S ⊆ Iio κ ∧ d.positive S}

include d in
theorem initial {p : P} {s : SetAt α} {η : O.{u}} (hη : η ≤ β)
    (hs : n.sets p (cut β (Iic η)) s) : κ ∈ s.val ↔ κ ≤ η := by
  obtain ⟨q,hq,b,hb⟩ := n.sets_dense p (atom β η)
  have ha := n.agreement (show n.lists q (emptyList β) (emptyList α) from n.constant q .zeroList) hb
  rw [eqSet_atom hη] at ha
  have he := n.sets_unique (n.mono hq hs) ha
  rw [he]
  change (κ ≤ α ∧ ∅ = b.val ∩ Iio κ) ↔ κ ≤ η
  rw [n.restrict_at hb d.fixed,cut_val (Set.singleton_subset_iff.mpr hη)]
  constructor
  · intro h
    by_contra hn
    have hm : η ∈ {η} ∩ Iio κ := ⟨mem_singleton _,lt_of_not_ge hn⟩
    exact (h.2.symm ▸ hm : η ∈ (∅ : Set O))
  · intro h
    exact ⟨d.le_target,(Set.eq_empty_iff_forall_not_mem.mpr (by
      rintro x ⟨hx,hm⟩; exact (not_lt_of_ge h) ((Set.mem_singleton_iff.mp hx) ▸ hm))).symm⟩

theorem univ : d.positive (Iio κ) := by
  obtain ⟨q,hq,s,hs⟩ := n.sets_dense d.condition (cut β (Iic κ))
  have he : Iio κ = Iic κ \ {κ} := by ext x; change x < κ ↔ x ≤ κ ∧ x ≠ κ; exact lt_iff_le_and_ne
  rw [he,positive,cut_diff]
  exact ⟨q,hq,_,n.intersect hs (n.complement (n.mono hq d.atom_value)),
    (d.initial (d.le_target.trans d.le_source) hs).mpr le_rfl,d.le_target,d.omitted⟩

theorem empty : ¬ d.positive ∅ := by
  rintro ⟨q,_,s,hs,hκ⟩
  have h : cut β ∅ = emptySet β := Subtype.ext (empty_inter _)
  rw [h] at hs
  have he : s = emptySet α := n.sets_unique hs (n.constant q .empty)
  rw [he] at hκ
  exact hκ

theorem upward {S T : Set O.{u}} (hST : S ⊆ T) (hs : d.positive S) : d.positive T := by
  obtain ⟨q,hq,s,hs,hm⟩ := hs
  obtain ⟨r,hr,t,ht⟩ := n.sets_dense q (cut β T)
  have h := n.intersect (n.mono hr hs) ht
  rw [← cut_cap,inter_eq_left.mpr hST] at h
  have he := n.sets_unique (n.mono hr hs) h
  exact ⟨r,hr.trans hq,t,ht,(show κ ∈ (cap s t).val from he ▸ hm).2⟩

theorem tail {S : Set O.{u}} (hs : d.positive S) {η : O.{u}} (hη : η < κ) : d.positive (S \ Iic η) := by
  obtain ⟨q,hq,s,hs,hm⟩ := hs
  obtain ⟨r,hr,t,ht⟩ := n.sets_dense q (cut β (Iic η))
  rw [positive,cut_diff]
  exact ⟨r,hr.trans hq,_,n.intersect (n.mono hr hs) (n.complement ht),hm,d.le_target,
    fun hv => (not_le_of_gt hη) ((d.initial (hη.le.trans (d.le_target.trans d.le_source)) ht).mp hv)⟩

theorem agree_positive {S : Set O.{u}} (hs : d.positive S) (A : ListAt β) :
    ∃ B ⊆ Iio κ, d.positive (S ∩ (eqSet A (cut β B)).val) := by
  obtain ⟨q,hq,s,hs,hm⟩ := hs
  obtain ⟨r,hr,a,ha⟩ := n.lists_dense q A
  let B := a.entry κ
  have hB := a.below κ
  obtain ⟨t,ht,b,hb⟩ := n.sets_dense r (cut β B)
  have he := n.agreement (n.mono ht ha) hb
  have hcut : cut β (eqSet A (cut β B)).val = eqSet A (cut β B) := Subtype.ext (cut_val (eqSet A _).prop)
  refine ⟨B,hB,t,ht.trans (hr.trans hq),cap s (eqSet a b),?_,hm,d.le_target,?_⟩
  · rw [cut_cap,hcut]
    exact n.intersect (n.mono (ht.trans hr) hs) he
  · rw [n.restrict_at hb d.fixed,cut_val (fun x hx => (hB hx).le.trans (d.le_target.trans d.le_source)),inter_eq_left.mpr hB]

theorem list_family : ListFamily d.family κ where
  univ := ⟨Subset.rfl,d.univ⟩
  empty h := d.empty h.2
  below := fun _ h => h.1
  upward := fun _ _ hs hst ht => ⟨ht,d.upward hst hs.2⟩
  tail := fun _ hs _ he => ⟨fun _ hv => hs.1 hv.1,d.tail hs.2 he⟩
  lists := by
    intro S hS A hA
    let L := atList β (fun ξ => if h : ξ ∈ S then A ⟨ξ,h⟩ else ∅)
    obtain ⟨B,hB,hh⟩ := d.agree_positive hS.2 L
    refine ⟨B,hB,_,⟨fun _ h => hS.1 h.1,hh⟩,?_⟩
    intro ξ hξ
    refine ⟨hξ.1,?_⟩
    have he := hξ.2.2
    change L.entry ξ = (cut β B).val ∩ Iio ξ at he
    simpa [L,atList,(hS.1 hξ.1).le.trans (d.le_target.trans d.le_source),hξ.1,
      inter_eq_left.mpr (hA ⟨ξ,hξ.1⟩),cut_val (fun _ hx => (hB hx).le.trans (d.le_target.trans d.le_source))] using he

end Critical
end Name
end
end Cotorsion.Ineffable
