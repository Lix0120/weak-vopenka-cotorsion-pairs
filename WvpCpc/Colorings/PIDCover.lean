import WvpCpc.Colorings.PIDIdeal
import WvpCpc.Colorings.BooleanFinite

namespace Cotorsion.Colorings.Coloring
open Set BooleanNames
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u} [SemilatticeSup D] (c : Coloring D)

/-- A set orthogonal to the P-ideal has finitely many colors below a fixed ground bound. -/
theorem forced_bounded_orthogonal {b : B} (Z : D → B) (E : D)
    (hZ : ∀ d ≤ b, ∀ S : D → B, SubsetAt d S Z → c.colorIdeal d S → FiniteAt d S)
    {d : B} (hd : d ≤ b) (hn : d ≠ ⊥) :
    ∃ e ≤ d, e ≠ ⊥ ∧ ∃ n, ∀ x ≤ E, n < c.c x E → Disjoint e (Z x) := by
  classical
  let V (n : ℕ) (x : D) : B := if x ≤ E ∧ c.c x E = n then Z x else ⊥
  let f (n : ℕ) := select (V n)
  let S (x : D) := ⨆ n, (f n).val x
  have hZ' (n : ℕ) (x : D) : (f n).val x ≤ Z x := (select_le _ x).trans (by
    by_cases h : x ≤ E ∧ c.c x E = n <;> simp [V,h])
  have ht : CountableAt d S := ⟨f,fun _ => inf_le_right⟩
  have upper (x : D) (hx : d ⊓ S x ≠ ⊥) : x ≤ E := by
    obtain ⟨n,hh⟩ := nonzero_inf_iSup d (fun n => (f n).val x) hx
    by_contra he
    have hz : (f n).val x = ⊥ := bot_unique (by simpa [f,V,he] using select_le (V n) x)
    exact hh (by simp [hz])
  have yes : c.colorIdeal d S := (c.at_ground_bound ht upper).2 (fun n => by
    apply finite_subset (T := fun x => ⨆ k ∈ Finset.range (n+1), (f k).val x) _
      (finite_iSup_finset _ (fun k => (f k).val) d (fun k _ => finite_of_element d (f k)))
    intro x
    by_cases hx : x ∈ c.B n E
    · simp only [colorPart,hx,if_pos,S,inf_iSup_eq]
      apply iSup_le
      intro k
      by_cases h : k = c.c x E
      · exact le_iSup_of_le k (le_iSup_of_le (Finset.mem_range.2 (Nat.lt_succ_of_le (h ▸ hx.2))) inf_le_right)
      · have hn' : ¬ (x ≤ E ∧ c.c x E = k) := fun he => h he.2.symm
        have hz : (f k).val x = ⊥ := bot_unique (by simpa [V,hn'] using select_le (V k) x)
        simp [hz]
    · simp [colorPart,hx])
  have hfin := hZ d hd S (fun x => inf_le_right.trans (iSup_le (fun k => hZ' k x))) yes
  obtain ⟨e,he,en,T,hT⟩ := hfin d le_rfl hn
  refine ⟨e,he,en,T.sup (fun x => c.c x E),fun x hx hbig => disjoint_iff.2 ?_⟩
  by_contra hne
  let k := c.c x E
  have hsup : e ⊓ Z x ≤ (f k).support := by
    rw [show (f k).support = ⨆ z, V k z from select_support (V k)]
    exact le_iSup_of_le x (by simp [V,k,hx])
  obtain ⟨y,hy⟩ := dense_iSup (f k).val hsup hne
  have ht' : y ∈ T := by
    by_contra hout
    apply hy
    exact disjoint_iff.1 ((hT y hout).mono inf_le_left (le_iSup (fun j => (f j).val y) k))
  have hcol : c.c y E = k := by
    by_contra no
    have hz : (f k).val y = ⊥ := bot_unique (by simpa [V,no] using select_le (V k) y)
    exact hy (by simp [hz])
  exact (not_lt_of_ge (Finset.le_sup (f := fun x => c.c x E) ht')) (hbig.trans_eq hcol.symm)

end
end Cotorsion.Colorings.Coloring
