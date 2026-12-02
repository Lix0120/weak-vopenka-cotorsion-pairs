import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.Data.Set.Countable

namespace Cotorsion.Generic
open Set Cardinal Function
universe u
noncomputable section

/-- The union of the chain of countable sets in the game argument of Theorem 3.1. -/
theorem exists_hull {D Ω : Type u} [Preorder D] (index : D ↪ Ω) (start : D)
    (upper : ∀ s : Set D, #s ≤ ℵ₁ → ∃ d, ∀ j ∈ s, j ≤ d)
    (op : Ω → Ω → Set Ω) (hc : ∀ x y, (op x y).Countable) :
    ∃ N : Set Ω, index start ∈ N ∧ (∀ x ∈ N, ∀ y ∈ N, op x y ⊆ N) ∧
      (∃ A : D, ∀ i, index i ∈ N → i ≤ A) ∧
      (∀ f : ℕ → D, (∀ n, index (f n) ∈ N) → ∃ d, index d ∈ N ∧ ∀ n, f n ≤ d) := by
  classical
  let L := (ℵ₁ : Cardinal.{u}).ord.toType
  have ne : Nonempty L := Cardinal.mk_ne_zero_iff.mp
    ((aleph0_pos.trans aleph0_lt_aleph_one).trans_eq (mk_ord_toType _).symm).ne'
  have bound (s : Set L) (hs : s.Countable) : ∃ i : L, ∀ j ∈ s, j < i := by
    by_contra! h
    have hcof := Order.cof_le (· ≤ ·) h
    rw [← Ordinal.cof_eq_cof_toType,isRegular_aleph_one.cof_eq] at hcof
    exact (not_le_of_gt ((countable_iff_lt_aleph_one _).mp hs)) hcof
  let cnt := {a : Set Ω // a.Countable}
  let lim (i : L) (v : ∀ j : L, j < i → cnt) : cnt := by
    letI : Countable (Iio i) := (countable_iff_lt_aleph_one _).mpr (mk_Iio_ord_toType i)
    exact ⟨insert (index start) (⋃ j : Iio i,(v j.val j.prop).val), (Set.countable_iUnion (fun _ => Subtype.prop _)).insert _⟩
  have ub (b : cnt) : ∃ d : D, ∀ i, index i ∈ b.val → i ≤ d :=
    upper (index ⁻¹' b.val) ((countable_iff_lt_aleph_one _).mp (b.prop.preimage index.injective)).le
  let close (b : cnt) : cnt :=
    ⟨insert (index (ub b).choose) (b.val ∪ ⋃ x ∈ b.val, ⋃ y ∈ b.val, op x y),
      (b.prop.union (b.prop.biUnion (fun x _ => b.prop.biUnion (fun y _ => hc x y)))).insert _⟩
  let step (i : L) (v : ∀ j : L, j < i → cnt) := close (lim i v)
  let m : L → cnt := wellFounded_lt.fix step
  let prev (i : L) := lim i (fun j _ => m j)
  have eqn (i : L) : m i = close (prev i) := WellFounded.fix_eq _ _ _
  have incl (i : L) : (prev i).val ⊆ (m i).val := by
    rw [eqn i]; exact fun _ hx => Or.inr (Or.inl hx)
  have eventually {i j : L} (h : i < j) : (m i).val ⊆ (prev j).val :=
    fun _ hx => Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hx⟩)
  let N := ⋃ i : L,(m i).val
  have size : #N ≤ ℵ₁ := by
    have h := Cardinal.mk_iUnion_le_lift (fun i : L => (m i).val)
    simp only [lift_id,mk_ord_toType] at h
    refine h.trans ?_
    change #L * _ ≤ _
    rw [show #L = (ℵ₁ : Cardinal.{u}) from mk_ord_toType _]
    exact (mul_le_mul_left' (ciSup_le' fun i => ((countable_iff_lt_aleph_one _).mp (m i).prop).le) _).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le)
  refine ⟨N,mem_iUnion.mpr ⟨ne.some,incl _ (Or.inl rfl)⟩,?_,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨k,hk⟩ := bound {i,j} (by simp)
    apply mem_iUnion.mpr
    refine ⟨k,?_⟩
    rw [eqn k]
    exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨x,eventually (hk _ (by simp)) hi,mem_iUnion₂.mpr
      ⟨y,eventually (hk _ (by simp)) hj,hz⟩⟩))
  · let e : (index ⁻¹' N) ↪ N := ⟨fun i => ⟨index i.val,i.prop⟩,fun a b h => Subtype.ext (index.injective (congrArg Subtype.val h))⟩
    exact upper _ (e.cardinal_le.trans size)
  · intro f hf
    choose g hg using fun n => mem_iUnion.mp (hf n)
    obtain ⟨i,hi⟩ := bound (range g) (Set.countable_range g)
    refine ⟨(ub (prev i)).choose,mem_iUnion.mpr ⟨i,?_⟩,fun n => (ub _).choose_spec _ (eventually (hi _ (mem_range_self n)) (hg n))⟩
    rw [eqn i]
    exact Or.inl rfl

end
end Cotorsion.Generic
