import WvpCpc.Colorings.BooleanDescent

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal Cotorsion.Forcing
universe u
noncomputable section
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- A Boolean enumeration of a ground set by ω has at most τ ground values under the τ⁺-cc. -/
theorem uncountable_of_cc {τ κ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hk : τ < κ)
    (cc : ChainCondition τ (Pos B)) {d : B} (hn : d ≠ ⊥) :
    ¬ CountableAt d (check (univ : Set κ.out)) := by
  rintro ⟨f,hf⟩
  let T (n : ℕ) : Set κ.out := {x | (f n).val x ≠ ⊥}
  have h (x : κ.out) : x ∈ ⋃ n, T n := by
    have hd : d ≤ ⨆ n, (f n).val x := by simpa [check] using hf x
    obtain ⟨n,hn'⟩ := dense_iSup _ hd hn
    exact mem_iUnion.mpr ⟨n,fun hz => hn' (by simp [hz])⟩
  have size : #(⋃ n, T n) ≤ τ := by
    have hs := mk_iUnion_le_lift T
    simp only [mk_nat,lift_aleph0,lift_id,lift_uzero] at hs
    exact hs.trans ((mul_le_mul' hτ (ciSup_le' fun n => (f n).domain_card cc)).trans_eq (mul_eq_self hτ))
  have he : (⋃ n, T n) = Set.univ := eq_univ_of_forall h
  rw [he,mk_univ,mk_out] at size
  exact (not_le_of_gt hk) size

/-- A cardinal above the size of the forcing and a given ground cardinal. -/
theorem exists_forcing_cardinal (P : Type u) [Preorder P] (μ : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, ℵ₁ ≤ κ ∧ μ ≤ κ ∧ ChainCondition κ (P × P) ∧
      ∀ d : RegularOpen P, d ≠ ⊥ → ¬ CountableAt d (check (univ : Set κ.out)) := by
  let τ := max (max (ℵ₀ : Cardinal.{u}) (#P)) μ
  have ht : ℵ₀ ≤ τ := (le_max_left _ _).trans (le_max_left _ _)
  have hp : #P ≤ τ := (le_max_right _ _).trans (le_max_left _ _)
  have cc : ChainCondition τ (P × P) := by
    intro a _
    apply (mk_subtype_le _).trans
    simp only [mk_prod,lift_id]
    exact (mul_le_mul' hp hp).trans_eq (mul_eq_self ht)
  have lt : τ < Order.succ τ := Order.lt_succ _
  refine ⟨Order.succ τ,?_,(le_max_right _ _).trans lt.le,fun a ha => (cc a ha).trans lt.le,?_⟩
  · simpa only [← succ_aleph0] using Order.succ_le_succ ht
  · intro d hd
    exact uncountable_of_cc ht lt (square_regularOpen cc).of_square hd

end
end Cotorsion.Colorings.BooleanNames
