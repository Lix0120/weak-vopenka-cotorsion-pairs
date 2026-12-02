import WvpCpc.Colorings.Descent

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {P D : Type u} [Preorder P] [Preorder D] {κ : Cardinal.{u}}

/-- The countable cover has a cofinal member below a condition. -/
theorem cofinal_cover [Nonempty P] (cc : ChainCondition κ P) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a)
    (hκ : ℵ₀ ≤ κ) (U : ℕ → P → D → Prop) (mono : ∀ n {p q x}, q ≤ p → U n p x → U n q x)
    (cover : ∀ p x, ∃ q ≤ p, ∃ n, U n q x) :
    ∃ n p, ∀ q ≤ p, ∀ x, ∃ r ≤ q, ∃ y, x ≤ y ∧ U n r y := by
  classical
  by_contra! h
  let bad (n : ℕ) := {p : P | ∃ x : D, ∀ r ≤ p, ∀ y, x ≤ y → ¬ U n r y}
  have dense (n : ℕ) (p : P) : ∃ q ≤ p, q ∈ bad n := h n p
  choose B sub ant pred using fun n => maximal_antichain (bad n)
  choose point large using fun n (p : B n) => sub n p.prop
  have card (n : ℕ) : #(range (point n)) ≤ κ := mk_range_le.trans (cc (B n) (ant n))
  choose d hd using fun n => upper (range (point n)) (card n)
  have count : #(range d) ≤ κ := by
    have hc : (range d).Countable := countable_range _
    exact hc.le_aleph0.trans hκ
  obtain ⟨z,hz⟩ := upper (range d) count
  obtain ⟨p,_,n,hp⟩ := cover (Classical.choice ‹Nonempty P›) z
  obtain ⟨q,hq,hbad⟩ := dense n p
  obtain ⟨b,hb,compat⟩ := pred n q hbad
  obtain ⟨t,ht,ht'⟩ := Classical.not_not.mp compat
  let i : B n := ⟨b,hb⟩
  exact large n i t ht' z ((hd n (mem_range_self i)).trans (hz (mem_range_self n))) (mono n (ht.trans hq) hp)

end Cotorsion.Colorings
