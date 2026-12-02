import WvpCpc.Colorings.Fine
import WvpCpc.OneRing.Theorem
import Mathlib.Order.Filter.CardinalInter
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Cotorsion.Colorings
open Set Cardinal Filter OneRing QuotientIdeal
universe u
noncomputable section

/-- The filter extension formulation of ω₁-strong compactness. -/
def OmegaOneStronglyCompact (μ : Cardinal.{u}) : Prop :=
  ∀ (Y : Type u) (F : Filter Y), F.NeBot → CardinalInterFilter F μ →
    ∃ U : Ultrafilter Y, ↑U ≤ F ∧ CountableInterFilter (U : Filter Y)

theorem cardinalInter_atTop {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (X : Type u) :
    CardinalInterFilter (atTop : Filter (SmallSets κ X)) (Order.succ κ) := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨hk⟩
  constructor
  intro S hS hF
  choose f hf using fun s : S => mem_atTop_sets.mp (hF s s.prop)
  obtain ⟨b,hb⟩ := smallSets_upper hk (range f) (mk_range_le.trans (Order.lt_succ_iff.mp hS))
  exact mem_atTop_sets.mpr ⟨b,fun a ha s hs => hf ⟨s,hs⟩ a ((hb (mem_range_self (⟨s,hs⟩ : S))).trans ha)⟩

def ultrafilterIdeal {Y : Type u} (U : Ultrafilter Y) : Order.Ideal (Set Y) where
  carrier := {a | aᶜ ∈ (U : Filter Y)}
  lower' _ _ h hs := Filter.mem_of_superset hs (Set.compl_subset_compl.mpr h)
  nonempty' := ⟨∅,by change (∅ : Set Y)ᶜ ∈ (U : Filter Y); rw [compl_empty]; exact Filter.univ_mem⟩
  directed' := by
    intro a ha b hb
    exact ⟨a ∪ b,by change (a ∪ b)ᶜ ∈ (U : Filter Y); rw [compl_union]; exact Filter.inter_mem ha hb,
      subset_union_left,subset_union_right⟩

theorem fineIdeal_of_ultrafilter {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {X : Type u}
    (U : Ultrafilter (SmallSets κ X)) (hU : ↑U ≤ (atTop : Filter (SmallSets κ X))) [CountableInterFilter (U : Filter (SmallSets κ X))] :
    ∃ I : FineIdeal κ X, ChainCondition κ (Positive I.J × Positive I.J) := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨hk⟩
  let I : FineIdeal κ X := {
    J := ultrafilterIdeal U
    proper := by change ¬ (Set.univ : Set (SmallSets κ X))ᶜ ∈ (U : Filter _); simp
    countablyComplete := by
      intro a ha
      change (⋃ n, a n)ᶜ ∈ (U : Filter _)
      rw [compl_iUnion]
      exact countable_iInter_mem.mpr ha
    fine := by
      intro x
      change {a : SmallSets κ X | x ∉ a.val}ᶜ ∈ (U : Filter _)
      apply hU
      refine mem_atTop_sets.mpr ⟨⟨{x},by simpa using one_le_aleph0.trans hk⟩,fun y hy => ?_⟩
      exact fun h => h (hy (mem_singleton _)) }
  have pos (p : Positive I.J) : p.val = mk I.J Set.univ := by
    obtain ⟨a,ha,hn⟩ := exists_rep I.J p
    rw [← ha]
    apply le_antisymm (mk_mono _ (subset_univ a)) ((mk_le _ _ _).mpr ?_)
    change (Set.univ \ a)ᶜ ∈ (U : Filter _)
    have e : a ∈ U := by
      by_contra h
      exact hn (Ultrafilter.compl_mem_iff_not_mem.mpr h)
    have he : (Set.univ \ a)ᶜ = a := by ext x; simp
    rw [he]
    exact e
  haveI : Subsingleton (Positive I.J) := ⟨fun a b => Subtype.ext ((pos a).trans (pos b).symm)⟩
  exact ⟨I,fun a _ => (show a.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _).cardinalMk_le_one.trans (one_le_aleph0.trans hk)⟩

theorem fineIdeal_of_stronglyCompact {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (sc : OmegaOneStronglyCompact (Order.succ κ))
    (X : Type u) : ∃ I : FineIdeal κ X, ChainCondition κ (Positive I.J × Positive I.J) := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨hk⟩
  obtain ⟨U,hu,inst⟩ := sc _ atTop inferInstance (cardinalInter_atTop hk X)
  exact fineIdeal_of_ultrafilter hk U hu

theorem wvp_iff_cpc_of_stronglyCompact (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ)
    (sc : OmegaOneStronglyCompact (Order.succ κ)) : WeakVopenka.{u} ↔ CPC.{u,u} :=
  (theorem_2_1 κ hk (proposition_B_1_i κ hk fun X _ =>
    fineIdeal_of_stronglyCompact (aleph0_lt_aleph_one.le.trans hk) sc X)).1

end
end Cotorsion.Colorings
