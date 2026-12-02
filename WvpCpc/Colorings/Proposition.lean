import WvpCpc.Colorings.ISPComparison
import WvpCpc.Colorings.StrongCompact
import WvpCpc.Colorings.ForcesPID
import WvpCpc.Colorings.ForcingISPBound

namespace Cotorsion
open Set Cardinal OneRing Forcing Colorings Colorings.BooleanNames Colorings.QuotientIdeal
universe u

/-- The forcing alternative in Proposition B.1. -/
theorem Colorings.proposition_B_1_ii {P : Type u} [Preorder P] (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ)
    (cc : ChainCondition κ (P × P)) {b : RegularOpen P} (hb : b ≠ ⊥)
    (unc : ∀ d ≤ b, d ≠ ⊥ → ¬ CountableAt d (check (univ : Set κ.out)))
    (alt : PIDAt b ∨ ∃ μ : Ordinal.{u}, 0 < μ ∧ BelowSuccessorAt b μ κ ∧ ISPAt b μ) :
    ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c := by
  rcases alt with hp|⟨μ,hm,hk',hs⟩
  · exact proposition_B_1_ii_pid κ hk cc hb hp unc
  · exact proposition_B_1_ii_isp κ hk cc hb μ hm hk' hs

/-- Proposition B.1. -/
theorem proposition_B_1 (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ)
    (alt : (∀ X : Type u, κ < #X → ∃ I : FineIdeal κ X, ChainCondition κ (Positive I.J × Positive I.J)) ∨
      ∃ (P : Type u) (_ : Preorder P) (b : RegularOpen P), b ≠ ⊥ ∧ ChainCondition κ (P × P) ∧
        (∀ d ≤ b, d ≠ ⊥ → ¬ CountableAt d (check (univ : Set κ.out))) ∧
        (PIDAt b ∨ ∃ μ : Ordinal.{u}, 0 < μ ∧ BelowSuccessorAt b μ κ ∧ ISPAt b μ)) :
    ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c := by
  rcases alt with h|⟨P,hP,b,hb,cc,unc,alt'⟩
  · exact proposition_B_1_i κ hk h
  · exact proposition_B_1_ii κ hk cc hb unc alt'

/-- If a condition forces ISP, CPC is equivalent to WVP. -/
theorem Colorings.wvp_iff_cpc_of_forced_isp {P : Type u} [Preorder P] {b : RegularOpen P}
    (hb : b ≠ ⊥) {μ : Ordinal.{u}} (hm : 0 < μ) (hp : ISPAt b μ) : WeakVopenka.{u} ↔ CPC.{u,u} := by
  obtain ⟨κ,hκ,hμ,cc,_⟩ := exists_forcing_cardinal P μ.card
  have h : μ < (Order.succ κ).ord := lt_ord.mpr (hμ.trans_lt (Order.lt_succ _))
  exact (theorem_2_1 κ hκ (proposition_B_1_ii_isp κ hκ cc hb μ hm (belowSuccessor_check h.le b) hp)).1

end Cotorsion
