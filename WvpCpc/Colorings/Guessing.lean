import WvpCpc.Colorings.Restriction
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {D : Type u} [SemilatticeSup D]

/-- The points and subsets of D in a guessing model. -/
structure Guessing (D : Type u) where
  points : Set D
  sets : Set (Set D)
  internal : ∀ a ⊆ points, a.Countable → ∃ b ∈ sets, b.Countable ∧ a ⊆ b
  countable_subset : ∀ b ∈ sets, b.Countable → b ⊆ points
  guess : ∀ a ⊆ points, (∀ b ∈ sets, b.Countable → a ∩ b ∈ sets) →
    ∃ h ∈ sets, h ∩ points = a

namespace Coloring
variable (c : Coloring D)

theorem bounded_of_guessing (N : Guessing D)
    (leD : BddAbove N.points)
    (leN : ∀ a ∈ N.sets, a.Countable → ∃ e ∈ N.points, ∀ x ∈ a, x ≤ e)
    (sep : ∀ b ∈ N.sets, ∀ y ∈ N.points, ∀ n, c.B n y ∩ b ∈ N.sets)
    (cofinal : ∀ H ∈ N.sets, (∀ z ∈ N.points, ∃ y ∈ H ∩ N.points, z ≤ y) → IsCofinal H)
    (reflects : ∀ H ∈ N.sets, ∀ n, (∀ x ∈ H ∩ N.points, ∀ y ∈ H ∩ N.points, x ≤ y → c.c x y ≤ n) →
      ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n) :
    ∃ H : Set D, IsCofinal H ∧ ∃ n : ℕ, ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n := by
  obtain ⟨t,ht⟩ := leD
  let T (n : ℕ) := {x : N.points | x.val ∈ c.B n t}
  have upper (f : ℕ → N.points) : ∃ y : N.points, ∀ i, f i ≤ y := by
    let a := range (Subtype.val ∘ f)
    obtain ⟨b,hb,hcount,hab⟩ := N.internal a (by rintro _ ⟨i,rfl⟩; exact (f i).prop) (countable_range _)
    obtain ⟨y,hy,hby⟩ := leN b hb hcount
    exact ⟨⟨y,hy⟩,fun i => hby _ (hab (mem_range_self i))⟩
  have cover (x : N.points) : ∃ n, x ∈ T n := ⟨c.c x.val t,ht x.prop,le_rfl⟩
  obtain ⟨n,hn⟩ := cofinal_of_cover upper cover
  let H₀ := c.B n t ∩ N.points
  have traces (b : Set D) (hb : b ∈ N.sets) (hcount : b.Countable) : H₀ ∩ b ∈ N.sets := by
    obtain ⟨z,hz,hbz⟩ := leN b hb hcount
    obtain ⟨y,hy,hzy⟩ := hn ⟨z,hz⟩
    have hy' : y.val ∈ c.B n t := hy
    have he : H₀ ∩ b = c.B n y.val ∩ b := by
      ext x
      constructor
      · rintro ⟨⟨hxt,_⟩,hx⟩
        refine ⟨?_,hx⟩
        rw [← c.restriction hy']
        exact ⟨hxt,(hbz _ hx).trans hzy⟩
      · rintro ⟨hxy,hx⟩
        rw [← c.restriction hy'] at hxy
        exact ⟨⟨hxy.1,N.countable_subset b hb hcount hx⟩,hx⟩
    exact he ▸ sep b hb y.val y.prop n
  obtain ⟨H,hH,he⟩ := N.guess H₀ inter_subset_right traces
  refine ⟨H,cofinal H hH ?_,n,reflects H hH n ?_⟩
  · intro z hz
    obtain ⟨y,hy,hzy⟩ := hn ⟨z,hz⟩
    exact ⟨y.val,he ▸ (show y.val ∈ H₀ from ⟨hy,y.prop⟩),hzy⟩
  · rw [he]
    exact fun _ hx _ hy h => c.B_bound hx.1 hy.1 h

end Coloring
end Cotorsion.Colorings
