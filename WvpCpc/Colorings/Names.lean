import WvpCpc.Colorings.Cover

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {P D I : Type u} [Preorder P] {κ : Cardinal.{u}}

/-- A name for a function between two ground sets, given by deciding conditions. -/
structure FunctionName (P I D : Type u) [Preorder P] where
  value : P → I → D → Prop
  mono : ∀ {q p i x}, q ≤ p → value p i x → value q i x
  unique : ∀ {p i x y}, value p i x → value p i y → x = y
  dense : ∀ p i, ∃ q ≤ p, ∃ x, value q i x

namespace FunctionName
variable (f : FunctionName P I D)

def possible (i : I) := {x | ∃ p, f.value p i x}

theorem possible_card (cc : ChainCondition κ P) (i : I) : #(f.possible i) ≤ κ := by
  classical
  choose q hq using fun x : f.possible i => x.prop
  have inject : Function.Injective q := fun x y h => Subtype.ext (f.unique (hq x) (h ▸ hq y))
  have ant : (range q).Pairwise Incompatible := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn ⟨r,hr,hs⟩
    exact hn (congrArg q (Subtype.ext (f.unique (f.mono hr (hq x)) (f.mono hs (hq y)))))
  exact (mk_range_eq _ inject).symm.le.trans (cc _ ant)

theorem ground_cover (cc : ChainCondition κ P) (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) :
    ∃ T : Set D, #T ≤ κ ∧ ∀ p i d, f.value p i d → d ∈ T := by
  refine ⟨⋃ i, f.possible i,?_,fun p i d h => Set.mem_iUnion_of_mem i (show d ∈ f.possible i from ⟨p,h⟩)⟩
  have h := mk_iUnion_le_lift f.possible
  simp only [lift_id] at h
  exact h.trans ((mul_le_mul' hI (ciSup_le' (f.possible_card cc))).trans_eq (mul_eq_self hκ))

theorem ground_bound [Preorder D] (cc : ChainCondition κ P) (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (upper : ∀ T : Set D, #T ≤ κ → BddAbove T) :
    ∃ C : D, ∀ p i d, f.value p i d → d ≤ C := by
  obtain ⟨T,hT,ht⟩ := f.ground_cover cc hκ hI
  obtain ⟨C,hC⟩ := upper T hT
  exact ⟨C,fun p i d hd => hC (ht p i d hd)⟩

end FunctionName
end Cotorsion.Colorings
