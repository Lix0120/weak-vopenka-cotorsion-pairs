import WvpCpc.Colorings.PIDIdeal
import WvpCpc.Colorings.BooleanFinite
import WvpCpc.Colorings.BooleanDescent

namespace Cotorsion.Colorings.Coloring
open Set Cardinal BooleanNames
universe u
noncomputable section
variable {B D : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup D] (c : Coloring D)
variable {κ : Cardinal.{u}}

/-- The name of a homogeneous subset for the first alternative of PID is countable. -/
theorem forced_countable_of_homogeneous {b : B} (Y : D → B)
    (hY : ∀ e ≤ b, ∀ S : D → B, SubsetAt e S Y → CountableAt e S → c.colorIdeal e S)
    (unc : ∀ e ≤ b, e ≠ ⊥ → ¬ CountableAt e (check (univ : Set κ.out)))
    (cc : ChainCondition κ (Pos B)) (hk : ℵ₀ ≤ κ) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) :
    CountableAt b Y := by
  classical
  let T := enumerated κ.out Y
  have hTY (x : D) : T x ≤ Y x := iSup_le (fun i => enumeration_le κ.out Y i x)
  obtain ⟨E,hE⟩ := ground_bound (I := κ.out) cc hk upper (by simp) b T
    ⟨enumeration κ.out Y,fun _ => inf_le_right⟩
  let V := fun n => c.colorPart T n E
  have hv (n : ℕ) : FiniteAt b (V n) := by
    apply finite_of_countable_subsets
    intro S hs hc
    have si : SubsetAt b S Y := fun x => (hs x).trans (by
      by_cases h : x ∈ c.B n E <;> simp [V,colorPart,h,hTY])
    have small := (hY b le_rfl S si hc).2 E n
    apply finite_subset (T := c.colorPart S n E) _ small
    intro x
    by_cases h : x ∈ c.B n E
    · simp [colorPart,h]
    · simpa [V,colorPart,h] using hs x
  have ct : CountableAt b T := by
    apply countable_subset (T := fun x => ⨆ n, V n x) _ (countable_iUnion V (fun n => countable_of_finite (hv n)))
    intro x
    by_cases hn : b ⊓ T x = ⊥
    · simp [hn]
    · have hh : x ∈ c.B (c.c x E) E := ⟨hE x hn,le_rfl⟩
      exact le_iSup_of_le (c.c x E) (by simp [V,colorPart,hh])
  exact countable_if_no_injection κ.out Y ct unc

end
end Cotorsion.Colorings.Coloring
