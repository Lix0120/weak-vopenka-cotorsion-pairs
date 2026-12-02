import WvpCpc.Colorings.BooleanEnumeration
import Mathlib.Data.Fintype.Card

namespace Cotorsion.Colorings.BooleanNames
open Set
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u}

private theorem decides_finset {I : Type*} [Nonempty D] (f : I → Element B D) (T : Finset I)
    {b : B} (hn : b ≠ ⊥) (ht : ∀ i, b ≤ (f i).support) :
    ∃ e ≤ b, e ≠ ⊥ ∧ ∃ g : I → D, ∀ i ∈ T, e ≤ (f i).val (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨b,le_rfl,hn,fun _ => Classical.choice inferInstance,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨e,he,en,g,hg⟩ := ih
    obtain ⟨x,hx⟩ := dense_iSup (f i).val (he.trans (ht i)) en
    refine ⟨e ⊓ (f i).val x,inf_le_left.trans he,hx,Function.update g i x,?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl|h
    · simp
    · have hj : j ≠ i := fun eq => hi (eq ▸ h)
      simpa [Function.update_of_ne hj] using (inf_le_left.trans (hg j h) : e ⊓ (f i).val x ≤ _)

theorem no_infinite_to_finite (f : ℕ → Element B D) {b : B} (hn : b ≠ ⊥)
    (tot : ∀ i, b ≤ (f i).support) (inj : ∀ x, Pairwise (fun i j => Disjoint ((f i).val x) ((f j).val x)))
    (T : Finset D) (ht : ∀ i x, x ∉ T → Disjoint b ((f i).val x)) : False := by
  classical
  obtain ⟨x,_⟩ := dense_iSup (f 0).val (tot 0) hn
  letI : Nonempty D := ⟨x⟩
  obtain ⟨e,he,en,g,hg⟩ := decides_finset f (Finset.range (T.card+1)) hn tot
  have h (i : Fin (T.card+1)) : e ≤ (f i.val).val (g i.val) := hg _ (Finset.mem_range.2 i.isLt)
  have hmem (i : Fin (T.card+1)) : g i.val ∈ T := by
    by_contra no
    exact en (bot_unique ((le_inf he (h i)).trans (disjoint_iff.1 (ht _ _ no)).le))
  let t (i : Fin (T.card+1)) : T := ⟨g i.val,hmem i⟩
  have hi : Function.Injective t := by
    intro i j eq
    by_contra ne
    have val : g i.val = g j.val := congrArg Subtype.val eq
    have en' := (disjoint_iff.1 (inj (g j.val) (show i.val ≠ j.val from fun h => ne (Fin.ext h)))).le
    exact en (bot_unique ((le_inf (val ▸ h i) (h j)).trans en'))
  have small := Fintype.card_le_of_injective t hi
  simp at small

theorem finite_of_countable_subsets {b : B} {S : D → B}
    (h : ∀ T : D → B, SubsetAt b T S → CountableAt b T → FiniteAt b T) : FiniteAt b S := by
  let T := enumerated ℕ S
  have hs : SubsetAt b T S := fun x => inf_le_right.trans (iSup_le (fun i => enumeration_le ℕ S i x))
  have hc : CountableAt b T := ⟨enumeration ℕ S,fun _ => inf_le_right⟩
  intro c hb hn
  obtain ⟨d,hd,dn,F,hF⟩ := h T hs hc c hb hn
  refine ⟨d,hd,dn,F,fun x hx => disjoint_iff.2 ?_⟩
  by_contra nonzero
  let e := d ⊓ S x
  have hout : e ≤ (T x)ᶜ := le_compl_iff_disjoint_right.2 ((hF x hx).mono_left inf_le_left)
  have ht (i : ℕ) : e ≤ (enumeration ℕ S i).support := (le_inf inf_le_right hout).trans (residual_support ℕ S x i)
  apply no_infinite_to_finite (enumeration ℕ S) nonzero ht (enumeration_disjoint ℕ S) F
  intro i y hy
  exact (hF y hy).mono inf_le_left (le_iSup (fun j => (enumeration ℕ S j).val y) i)

end
end Cotorsion.Colorings.BooleanNames
