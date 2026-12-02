import Mathlib.SetTheory.Cardinal.Cofinality

namespace Cotorsion.Ineffable
open Ordinal Cardinal Set Classical
universe u

def Unbounded (κ : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  ∀ η < κ, ∃ ξ ∈ S, η < ξ

structure Club (κ : Ordinal.{u}) (D : Set Ordinal.{u}) : Prop where
  below : D ⊆ Iio κ
  unbounded : Unbounded κ D
  closed : ∀ ξ < κ, ξ ≠ 0 → (∀ η < ξ, ∃ δ ∈ D, η < δ ∧ δ < ξ) → ξ ∈ D

def Stationary (κ : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  ∀ D, Club κ D → (S ∩ D).Nonempty

def ListProperty (F : Set (Set Ordinal.{u})) (κ : Ordinal.{u}) : Prop :=
  ∀ S ∈ F, ∀ (A : S → Set Ordinal.{u}), (∀ ξ, A ξ ⊆ Iio ξ.val) →
    ∃ B ⊆ Iio κ, ∃ H ∈ F, ∀ ξ ∈ H, ∃ h : ξ ∈ S, A ⟨ξ,h⟩ = B ∩ Iio ξ

/-- The family from the definition of complete ineffability. -/
structure Family (F : Set (Set Ordinal.{u})) (κ : Ordinal.{u}) : Prop where
  below : ∀ ⦃S⦄, S ∈ F → S ⊆ Iio κ
  upward : ∀ ⦃S T⦄, S ∈ F → S ⊆ T → T ⊆ Iio κ → T ∈ F
  stationary : ∀ ⦃S⦄, S ∈ F → Stationary κ S
  remove_zero : ∀ ⦃S⦄, S ∈ F → S \ {0} ∈ F
  lists : ListProperty F κ

def CompletelyIneffable (κ : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  ∃ c : Cardinal.{u}, κ = c.ord ∧ ℵ₀ < c ∧ c.IsRegular ∧
    ∃ F : Set (Set Ordinal.{u}), Family F κ ∧ S ∈ F

def I (κ : Ordinal.{u}) := CompletelyIneffable κ (Iio κ)

/-- The properties of the family obtained from a condition deciding κ. -/
structure ListFamily (F : Set (Set Ordinal.{u})) (κ : Ordinal.{u}) : Prop where
  univ : Iio κ ∈ F
  empty : ∅ ∉ F
  below : ∀ ⦃S⦄, S ∈ F → S ⊆ Iio κ
  upward : ∀ ⦃S T⦄, S ∈ F → S ⊆ T → T ⊆ Iio κ → T ∈ F
  tail : ∀ ⦃S⦄, S ∈ F → ∀ η < κ, S \ Iic η ∈ F
  lists : ListProperty F κ

namespace ListFamily
variable {F : Set (Set Ordinal.{u})} {κ : Ordinal.{u}} (h : ListFamily F κ)
include h

theorem unbounded {S : Set Ordinal.{u}} (hS : S ∈ F) : Unbounded κ S := by
  intro η hη
  have ht := h.tail hS η hη
  have ne : (S \ Iic η).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => h.empty (he ▸ ht))
  obtain ⟨ξ,hξ,h'⟩ := ne
  exact ⟨ξ,hξ,lt_of_not_ge h'⟩

/-- The singleton list of a regressive function has an unbounded constant set. -/
theorem regressive {S : Set Ordinal.{u}} (hS : S ∈ F) (f : S → Ordinal.{u})
    (hf : ∀ ξ, f ξ < ξ.val) (hκ : 0 < κ) :
    ∃ η : Ordinal.{u}, ∀ γ < κ, ∃ ξ : S, γ < ξ.val ∧ f ξ = η := by
  obtain ⟨B,_,H,hH,hagree⟩ := h.lists S hS (fun ξ => {f ξ}) (fun ξ => Set.singleton_subset_iff.mpr (hf ξ))
  obtain ⟨ξ₀,h₀,_⟩ := h.unbounded hH 0 hκ
  obtain ⟨hξ₀,e₀⟩ := hagree ξ₀ h₀
  refine ⟨f ⟨ξ₀,hξ₀⟩,fun γ hγ => ?_⟩
  obtain ⟨ξ,hξ,hgt⟩ := h.unbounded hH (max ξ₀ γ) (max_lt (h.below hH h₀) hγ)
  obtain ⟨hv,he⟩ := hagree ξ hξ
  have hm : f ⟨ξ₀,hξ₀⟩ ∈ B ∩ Iio ξ :=
    ⟨((e₀ ▸ Set.mem_singleton _) : f ⟨ξ₀,hξ₀⟩ ∈ B ∩ Iio ξ₀).1,
      (hf ⟨ξ₀,hξ₀⟩).trans ((le_max_left _ _).trans_lt hgt)⟩
  exact ⟨⟨ξ,hv⟩,(le_max_right _ _).trans_lt hgt,(Set.mem_singleton_iff.mp (he.symm ▸ hm)).symm⟩

theorem regular (hω : ω < κ) : κ = κ.cof.ord ∧ ℵ₀ < κ.cof ∧ κ.cof.IsRegular := by
  have he : κ = κ.cof.ord := by
    apply le_antisymm _ (Ordinal.ord_cof_le κ)
    by_contra hn
    have hl := lt_of_not_ge hn
    obtain ⟨f,hf⟩ := Ordinal.exists_fundamental_sequence κ
    let S := Iio κ \ Iic κ.cof.ord
    have hS : S ∈ F := h.tail h.univ _ hl
    have up (x : S) : ∃ t : Iio κ.cof.ord, x.val ≤ f t.val t.prop := by
      have hx : x.val < Ordinal.blsub κ.cof.ord f := (show x.val < κ from x.prop.1).trans_eq hf.blsub_eq.symm
      obtain ⟨t,ht,ht'⟩ := Ordinal.lt_blsub_iff.mp hx
      exact ⟨⟨t,ht⟩,ht'⟩
    let g (x : S) := (up x).choose
    obtain ⟨η,hη⟩ := h.regressive hS (fun x => (g x).val) (fun x => (g x).prop.trans (lt_of_not_ge x.prop.2)) (Ordinal.omega0_pos.trans hω)
    obtain ⟨x,_,hx⟩ := hη 0 (Ordinal.omega0_pos.trans hω)
    let b := f (g x).val (g x).prop
    have hb : b < κ := (Ordinal.lt_blsub f _ _).trans_eq hf.blsub_eq
    obtain ⟨y,hy,hy'⟩ := hη b hb
    have hxy : g y = g x := Subtype.ext (hy'.trans hx.symm)
    have hle := (up y).choose_spec
    change y.val ≤ f (g y).val (g y).prop at hle
    rw [hxy] at hle
    exact (not_le_of_gt hy) hle
  have hcard := Cardinal.omega0_lt_ord.mp (hω.trans_eq he)
  exact ⟨he,hcard,hcard.le,by nth_rw 1 [← he]⟩

theorem stationary {S : Set Ordinal.{u}} (hS : S ∈ F) (hκ : 0 < κ) : Stationary κ S := by
  intro D hD
  by_contra hn
  let T := S \ Iic 0
  have ht := h.tail hS 0 hκ
  have upper (x : T) : ∃ η < x.val, ∀ d ∈ D, d < x.val → d ≤ η := by
    by_contra hb
    push_neg at hb
    apply hn
    refine ⟨x.val,x.prop.1,hD.closed _ (h.below hS x.prop.1) (ne_of_gt (lt_of_not_ge x.prop.2)) ?_⟩
    intro η hη
    obtain ⟨d,hd,h₁,h₂⟩ := hb η hη
    exact ⟨d,hd,h₂,h₁⟩
  let f (x : T) := (upper x).choose
  obtain ⟨η,hη⟩ := h.regressive ht f (fun x => (upper x).choose_spec.1) hκ
  obtain ⟨x,_,he⟩ := hη 0 hκ
  have hηκ : η < κ := he ▸ ((upper x).choose_spec.1.trans (h.below hS x.prop.1))
  obtain ⟨d,hd,hgt⟩ := hD.unbounded η hηκ
  obtain ⟨y,hy,hy'⟩ := hη d (hD.below hd)
  exact (not_le_of_gt hgt) (((upper y).choose_spec.2 d hd hy).trans_eq hy')

theorem completelyIneffable (hω : ω < κ) {S : Set Ordinal.{u}} (hS : S ∈ F) :
    CompletelyIneffable κ S := by
  obtain ⟨he,hu,hr⟩ := h.regular hω
  refine ⟨κ.cof,he,hu,hr,F,⟨h.below,h.upward,fun _ hs => h.stationary hs (Ordinal.omega0_pos.trans hω),?_,h.lists⟩,hS⟩
  intro T ht
  have h₀ : Iic (0 : Ordinal.{u}) = {0} := by ext x; simp
  simpa only [h₀] using h.tail ht 0 (Ordinal.omega0_pos.trans hω)

end ListFamily
end Cotorsion.Ineffable
