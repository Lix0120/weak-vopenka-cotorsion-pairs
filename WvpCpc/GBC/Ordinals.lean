import WvpCpc.GBC.Material
import WvpCpc.Wilson.Strength
import Mathlib.SetTheory.ZFC.Ordinal

namespace Cotorsion.GBC
open Wilson
universe u

@[simp] theorem ordinalIn_material (a : ZFSet.{u}) : OrdinalIn MaterialMem a ↔ a.IsOrdinal :=
  ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm

theorem isTransitive_ordinalSet (α : Ordinal.{u}) : (ordinalSet α).IsTransitive := by
  intro y hy z hz
  obtain ⟨β,hβ,rfl⟩ := mem_ordinalSet_iff.1 hy
  obtain ⟨γ,hγ,rfl⟩ := mem_ordinalSet_iff.1 hz
  exact ordinalSet_mem_iff.2 (hγ.trans hβ)

theorem isOrdinal_ordinalSet (α : Ordinal.{u}) : (ordinalSet α).IsOrdinal := by
  refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.2 ⟨isTransitive_ordinalSet α,?_⟩
  intro y hy
  obtain ⟨β,_,rfl⟩ := mem_ordinalSet_iff.1 hy
  exact isTransitive_ordinalSet β

theorem ordinalSet_rank {x : ZFSet.{u}} (hx : x.IsOrdinal) : ordinalSet x.rank = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨α,hα,rfl⟩ := mem_ordinalSet_iff.1 hz
      obtain ⟨y,hy,hle⟩ := ZFSet.lt_rank_iff.1 hα
      have eq := ih y hy (hx.mem hy)
      obtain h | e := lt_or_eq_of_le hle
      · exact hx.isTransitive y hy (eq ▸ ordinalSet_mem_iff.2 h)
      · exact e ▸ eq.symm ▸ hy
    · exact fun hz => mem_ordinalSet_iff.2 ⟨z.rank,ZFSet.rank_lt_of_mem hz,ih z hz (hx.mem hz)⟩

/-- The ordinals in the material universe are precisely the indices of the ordinal towers. -/
theorem isOrdinal_iff {x : ZFSet.{u}} : x.IsOrdinal ↔ ∃ α : Ordinal.{u}, ordinalSet α = x :=
  ⟨fun h => ⟨_,ordinalSet_rank h⟩,fun ⟨α,e⟩ => e ▸ isOrdinal_ordinalSet α⟩

end Cotorsion.GBC
