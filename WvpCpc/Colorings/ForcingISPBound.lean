import WvpCpc.Colorings.StationaryGuessing
import WvpCpc.Colorings.PIdeal
import WvpCpc.Colorings.ForcingCardinal

namespace Cotorsion.Colorings
open Set Cardinal OneRing BooleanNames Cotorsion.Forcing
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The ordinal μ is at most the successor of the cardinal of the checked κ.
Every smaller ordinal is locally covered by a partial enumeration indexed by κ. -/
def BelowSuccessorAt (b : B) (μ : Ordinal.{u}) (κ : Cardinal.{u}) :=
  ∀ α < μ, ∀ q ≤ b, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ ∃ f : κ.out → Element B α.toType,
    ∀ x, r ≤ ⨆ i, (f i).val x

theorem belowSuccessor_of_cc {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {μ : Ordinal.{u}} {b : B} (hb : b ≠ ⊥)
    (cc : ChainCondition κ (Pos B)) (h : BelowSuccessorAt b μ κ) : μ ≤ (Order.succ κ).ord := by
  by_contra! hμ
  let α := (Order.succ κ).ord
  obtain ⟨r,_,hn,f,hf⟩ := h α hμ b le_rfl hb
  let T (i : κ.out) := {x : α.toType | (f i).val x ≠ ⊥}
  have hall : (⋃ i, T i) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := dense_iSup _ (hf x) hn
    exact Set.mem_iUnion_of_mem i (show x ∈ T i from fun hh => hi (by rw [hh,inf_bot_eq]))
  have card := mk_iUnion_le_lift T
  simp only [lift_id,mk_out,hall,mk_univ,mk_toType,α,card_ord] at card
  exact (Order.lt_succ κ).not_le (card.trans ((mul_le_mul' le_rfl (ciSup_le' fun i => (f i).domain_card cc)).trans_eq (mul_eq_self hk)))

theorem belowSuccessor_check {κ : Cardinal.{u}} {μ : Ordinal.{u}} (h : μ ≤ (Order.succ κ).ord) (b : B) :
    BelowSuccessorAt b μ κ := by
  classical
  intro α hα q _ hn
  have le : #α.toType ≤ #κ.out := by
    rw [mk_toType,mk_out]
    exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (hα.trans_le h))
  obtain ⟨e⟩ : Nonempty (α.toType ↪ κ.out) := le
  let f (i : κ.out) : Element B α.toType := ⟨fun x => if e x = i then ⊤ else ⊥,by
    intro x y hxy
    by_cases hx : e x = i <;> by_cases hy : e y = i <;> simp_all
    exact (hxy (e.injective (hx.trans hy.symm))).elim⟩
  exact ⟨q,le_rfl,hn,f,fun x => le_iSup_of_le (e x) (by simp [f])⟩

/-- Proposition B.1(ii), the forcing ISP alternative. -/
theorem proposition_B_1_ii_isp {P : Type u} [Preorder P] (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ)
    (cc : ChainCondition κ (P × P)) {b : RegularOpen P} (hb : b ≠ ⊥)
    (μ : Ordinal.{u}) (hμ : 0 < μ) (le : BelowSuccessorAt b μ κ) (isp : ISPAt b μ) :
    ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_lt_aleph_one.le.trans hk⟩
  intro X _
  apply (boundedSubadditive_iff _).mp
  intro f diag sub
  let c : Coloring (SmallSets κ X) := ⟨f,diag,sub⟩
  have cc' := square_regularOpen cc
  have hu := belowSuccessor_of_cc Fact.out hb cc'.of_square le
  obtain ⟨q,_,hn,H,n,cof,bound⟩ := bounded_name_of_reflection Fact.out hu c ⊥ hb (isp.reflects hμ)
    cc'.of_square (smallSets_upper Fact.out)
  obtain ⟨A,hA,hi⟩ := descend_name c cc' (smallSets_upper Fact.out) hn H n cof bound
  exact ⟨A,hA,n,hi⟩

end Cotorsion.Colorings
