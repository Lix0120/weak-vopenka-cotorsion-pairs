import WvpCpc.Colorings.Cover
import Mathlib.Order.Ideal
import Mathlib.Order.Antisymmetrization

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {V : Type u}

namespace QuotientIdeal
variable (J : Order.Ideal (Set V))

def Representative (_J : Order.Ideal (Set V)) := Set V

instance : Preorder (Representative J) where
  le x y := (x \ y : Set V) ∈ J
  le_refl x := by change (x \ x : Set V) ∈ J; rw [sdiff_self]; exact J.bot_mem
  le_trans x y z h k := J.lower (sdiff_triangle (α := Set V) x y z) (J.sup_mem h k)

abbrev Quotient := Antisymmetrization (Representative J) (· ≤ ·)
def mk (a : Set V) : Quotient J := toAntisymmetrization (α := Representative J) (· ≤ ·) a
abbrev Positive := {p : Quotient J // p ≠ mk J ∅}

theorem mk_le (a b : Set V) : mk J a ≤ mk J b ↔ a \ b ∈ J := Iff.rfl

theorem mk_mono {a b : Set V} (h : a ⊆ b) : mk J a ≤ mk J b := by
  apply (mk_le J _ _).mpr
  rw [sdiff_eq_bot_iff.mpr h]
  exact J.bot_mem

theorem mk_bot {a : Set V} : mk J a = mk J ∅ ↔ a ∈ J := by
  refine ⟨fun h => by simpa using (mk_le J _ _).mp h.le,fun h => ?_⟩
  exact le_antisymm ((mk_le J _ _).mpr (by simpa using h)) (mk_mono J (empty_subset _))

theorem exists_rep (p : Positive J) : ∃ a : Set V, mk J a = p.val ∧ a ∉ J := by
  let a := ofAntisymmetrization (α := Representative J) (· ≤ ·) p.val
  have h : mk J a = p.val := toAntisymmetrization_ofAntisymmetrization (α := Representative J) (· ≤ ·) _
  exact ⟨a,h,fun hi => p.prop (h.symm.trans ((mk_bot J).mpr hi))⟩

theorem positive_nonempty (proper : Set.univ ∉ J) : Nonempty (Positive J) :=
  ⟨⟨mk J Set.univ,fun h => proper ((mk_bot J).mp h)⟩⟩

theorem inter_nonempty {s t : Set V} (p : Positive J) (hs : p.val ≤ mk J s) (ht : p.val ≤ mk J t) :
    (s ∩ t).Nonempty := by
  classical
  obtain ⟨a,ha,hn⟩ := exists_rep J p
  have hsd := (mk_le J _ _).mp (ha.le.trans hs)
  have htd := (mk_le J _ _).mp (ha.le.trans ht)
  by_contra hempty
  apply hn
  apply J.lower _ (J.sup_mem hsd htd)
  intro x hx
  by_cases hx' : x ∈ s
  · exact Or.inr ⟨hx,fun h => hempty ⟨x,hx',h⟩⟩
  · exact Or.inl ⟨hx,hx'⟩

theorem cover (σ : ∀ a : ℕ → Set V, (∀ n, a n ∈ J) → (⋃ n, a n) ∈ J)
    (s : ℕ → Set V) (hs : (⋃ n, s n)ᶜ ∈ J) (p : Positive J) :
    ∃ q ≤ p, ∃ n, q.val ≤ mk J (s n) := by
  classical
  obtain ⟨a,ha,hn⟩ := exists_rep J p
  have h : ∃ n, a ∩ s n ∉ J := by
    by_contra! hall
    apply hn
    apply J.lower _ (J.sup_mem (σ _ hall) hs)
    intro x hx
    by_cases hx' : ∃ n, x ∈ s n
    · obtain ⟨n,hn⟩ := hx'
      exact Or.inl (Set.mem_iUnion_of_mem n (show x ∈ a ∩ s n from ⟨hx,hn⟩))
    · exact Or.inr (fun hh => hx' (Set.mem_iUnion.mp hh))
  obtain ⟨n,hn'⟩ := h
  exact ⟨⟨mk J (a ∩ s n),fun h => hn' ((mk_bot J).mp h)⟩,
    (mk_mono J inter_subset_left).trans ha.le,n,mk_mono J inter_subset_right⟩

end QuotientIdeal
end Cotorsion.Colorings
