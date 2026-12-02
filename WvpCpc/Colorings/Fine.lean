import WvpCpc.Colorings.Quotient
import WvpCpc.Colorings.PIdeal

namespace Cotorsion.Colorings
open Set Cardinal OneRing QuotientIdeal
universe u

structure FineIdeal (κ : Cardinal.{u}) (D : Type u) where
  J : Order.Ideal (Set (OneRing.SmallSets κ D))
  proper : Set.univ ∉ J
  countablyComplete : ∀ a : ℕ → Set (OneRing.SmallSets κ D), (∀ n, a n ∈ J) → (⋃ n, a n) ∈ J
  fine : ∀ x : D, {a : OneRing.SmallSets κ D | x ∉ a.val} ∈ J

theorem bounded_of_fine {κ : Cardinal.{u}} {D : Type u} [SemilatticeSup D] (hk : ℵ₀ ≤ κ)
    (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) (I : FineIdeal κ D)
    (cc : ChainCondition κ (Positive I.J × Positive I.J)) : BoundedSubadditive D := by
  classical
  letI : Nonempty (Positive I.J) := positive_nonempty _ I.proper
  intro f diag sub
  let c : Coloring D := ⟨f,diag,sub⟩
  choose E hE using fun a : SmallSets κ D => upper a.val a.prop
  let S (n : ℕ) (x : D) := {a : SmallSets κ D | x ∈ c.B n (E a)}
  let H (n : ℕ) (p : Positive I.J) (x : D) := p.val ≤ mk I.J (S n x)
  have mon (n : ℕ) {p q : Positive I.J} {x : D} (h : q ≤ p) (hp : H n p x) : H n q x := (show q.val ≤ p.val from h).trans hp
  have cover' (p : Positive I.J) (x : D) : ∃ q ≤ p, ∃ n, H n q x := by
    apply cover I.J I.countablyComplete (fun n => S n x) _ p
    apply I.J.lower _ (I.fine x)
    intro a ha hx
    exact ha (mem_iUnion_of_mem (f x (E a)) (show a ∈ S (f x (E a)) x from ⟨hE a hx,le_rfl⟩))
  obtain ⟨n,p,cof⟩ := cofinal_cover cc.of_square upper hk H mon cover'
  let U (r : Iic p) (x : D) := H n r.val x
  obtain ⟨A,hA,hb⟩ := c.descent n U (fun h hr => mon n h hr) (fun r x => by
    obtain ⟨s,hs,y,hy,hy'⟩ := cof r.val r.prop x
    exact ⟨⟨s,hs.trans r.prop⟩,hs,y,hy,hy'⟩) (fun r x y hx hy h => by
      obtain ⟨a,ha,ha'⟩ := inter_nonempty I.J r.val hx hy
      exact c.B_bound ha ha' h) (cc.below_square p) upper (⟨p,Set.mem_Iic.mpr (le_refl p)⟩ : Iic p)
  exact ⟨A,hA,n,hb⟩

/-- Proposition B.1(i). -/
theorem proposition_B_1_i (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ)
    (h : ∀ V : Type u, κ < #V → ∃ I : FineIdeal κ V, ChainCondition κ (Positive I.J × Positive I.J)) :
    ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c := by
  intro X hX
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_lt_aleph_one.le.trans hk⟩
  let D := SmallSets κ X
  let s (x : X) : D := ⟨{x},by simpa using one_le_aleph0.trans (Fact.out : ℵ₀ ≤ κ)⟩
  have inj : Function.Injective s := fun _ _ e => singleton_injective (congrArg Subtype.val e)
  obtain ⟨I,cc⟩ := h D (hX.trans_le (mk_le_of_injective inj))
  exact (boundedSubadditive_iff _).mp (bounded_of_fine Fact.out (smallSets_upper Fact.out) I cc)

end Cotorsion.Colorings
