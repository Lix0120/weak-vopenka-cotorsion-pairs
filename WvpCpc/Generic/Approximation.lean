import WvpCpc.Precover.Support
import WvpCpc.Generic.Game
import Mathlib.Data.Finset.Card

namespace Cotorsion
open Function Set
universe u v
noncomputable section

namespace PointedBasis
variable {B : Type v} (S : Set B) (x : B →₀ ZMod 2)

def projection : B →₀ ZMod 2 := by
  classical
  exact _root_.Finsupp.filter (· ∈ S) x

theorem projection_apply (b : B) [Decidable (b ∈ S)] : projection S x b = if b ∈ S then x b else 0 := by
  classical
  by_cases h : b ∈ S <;> simp [projection,_root_.Finsupp.filter_apply,h]

theorem projection_supported : ∀ b ∈ (projection S x).support, b ∈ S := by
  classical
  intro b hb
  by_contra hn
  exact _root_.Finsupp.mem_support_iff.mp hb (by simp [projection_apply,hn])

theorem error_subset {y : B →₀ ZMod 2} (hy : ∀ b ∈ y.support, b ∈ S) :
    (x - projection S x).support ⊆ (x - y).support := by
  classical
  intro b hb
  by_cases h : b ∈ S
  · exact False.elim (_root_.Finsupp.mem_support_iff.mp hb (by simp [projection_apply,h]))
  · have z : y b = 0 := _root_.Finsupp.not_mem_support_iff.mp (fun hb => h (hy b hb))
    exact _root_.Finsupp.mem_support_iff.mpr (by simpa [projection_apply,h,z] using _root_.Finsupp.mem_support_iff.mp hb)

theorem unique_minimum {y : B →₀ ZMod 2} (hy : ∀ b ∈ y.support, b ∈ S)
    (e : (x - y).support.card ≤ (x - projection S x).support.card) : y = projection S x := by
  classical
  have eqn := Finset.eq_of_subset_of_card_le (error_subset S x hy) e
  ext b
  by_cases h : b ∈ S
  · have hn : b ∉ (x - projection S x).support := _root_.Finsupp.not_mem_support_iff.mpr (by simp [projection_apply,h])
    rw [eqn] at hn
    have eb := sub_eq_zero.mp (_root_.Finsupp.not_mem_support_iff.mp hn : x b - y b = 0)
    simpa [projection_apply,h] using eb.symm
  · have z : y b = 0 := _root_.Finsupp.not_mem_support_iff.mp (fun hb => h (hy b hb))
    simp [projection_apply,h,z]

end PointedBasis

namespace PointedBasis
variable {D : Type u} [SemilatticeSup D] (P : PointedBasis.{u,v} D)

theorem support_push_le {i j : D} (h : i ≤ j) (x : P.Vec j) : (P.push h x).support.card ≤ x.support.card := by
  classical
  have lift (b : (P.push h x).support) : ∃ c : x.support, P.point h c.val = some b.val := by
    obtain ⟨c,hc,he⟩ := P.exists_point_of_mem_support h x _ b.prop
    exact ⟨⟨c,hc⟩,he⟩
  let f (b : (P.push h x).support) := (lift b).choose
  have hf : Injective f := by
    intro b c e
    apply Subtype.ext
    apply Option.some.inj
    rw [← (lift b).choose_spec,← (lift c).choose_spec]
    exact congrArg (fun c : x.support => P.point h c.val) e
  simpa using Fintype.card_le_of_injective f hf

end PointedBasis
end
end Cotorsion
