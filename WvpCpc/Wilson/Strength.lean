import WvpCpc.Wilson.Stages
import Mathlib.ModelTheory.ElementaryMaps

namespace Cotorsion.Wilson
open FirstOrder Set
universe u

/-- The von Neumann ordinal corresponding to α. -/
noncomputable def ordinalSet (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio α => ordinalSet i.val
termination_by α
decreasing_by exact i.2

theorem mem_ordinalSet_iff {x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ ordinalSet α ↔ ∃ ξ < α, ordinalSet ξ = x := by
  rw [ordinalSet,ZFSet.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.2,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

@[simp] theorem rank_ordinalSet (α : Ordinal.{u}) : (ordinalSet α).rank = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_antisymm
    · apply ZFSet.rank_le_iff.mpr
      intro y hy
      obtain ⟨ξ,hξ,rfl⟩ := mem_ordinalSet_iff.mp hy
      rwa [ih ξ hξ]
    · by_contra! h
      have hm := mem_ordinalSet_iff.mpr ⟨(ordinalSet α).rank,h,rfl⟩
      simpa only [ih _ h,lt_self_iff_false] using ZFSet.rank_lt_of_mem hm

theorem ordinalSet_injective : Function.Injective ordinalSet.{u} :=
  fun _ _ e => by simpa only [rank_ordinalSet] using congrArg ZFSet.rank e

@[simp] theorem ordinalSet_mem_iff {ξ α : Ordinal.{u}} :
    ordinalSet ξ ∈ ordinalSet α ↔ ξ < α := by
  rw [mem_ordinalSet_iff]
  exact ⟨fun ⟨i,hi,e⟩ => ordinalSet_injective e ▸ hi,fun h => ⟨ξ,h,rfl⟩⟩

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The language with the single binary relation ∈. -/
def setLanguage : Language := ⟨fun _ => Empty,MembershipSymbol⟩
  deriving Language.IsRelational

instance materialStructure : setLanguage.Structure ZFSet.{u} where
  RelMap | .mem => fun x => x 0 ∈ x 1

instance classStructure (M : Set ZFSet.{u}) : setLanguage.Structure M where
  RelMap | .mem => fun x => (x 0).val ∈ (x 1).val

/-- A witness to β-C-strength relative to ZFSet.{u}, with the critical point
specified by the sets of rank less than κ and the image of κ. -/
structure StrongWitness (C : Set ZFSet.{u}) (κ β : Ordinal.{u}) where
  M : Set ZFSet.{u}
  transitive : ∀ ⦃x y : ZFSet.{u}⦄, y ∈ M → x ∈ y → x ∈ M
  j : ZFSet.{u} ↪ₑ[setLanguage] M
  fixed : ∀ x ∈ V κ, (j x).val = x
  moved : ordinalSet κ ∈ (j (ordinalSet κ)).val
  contains : (V β).toSet ⊆ M
  agrees : ∀ x ∈ V β, x ∈ (j ((V β).sep (· ∈ C))).val ↔ x ∈ C

end Cotorsion.Wilson
