import WvpCpc.GBC.Hierarchy
import WvpCpc.GBC.Ordinals

namespace Cotorsion.GBC
open Wilson
universe u

/-- The graph of the material cumulative hierarchy, indexed by the von Neumann ordinals. -/
def hierarchyClass : Set ZFSet.{u} := {p | ∃ α : Ordinal.{u}, p = ZFSet.pair (ordinalSet α) (V α)}

theorem hierarchyClass_rel (a v : ZFSet.{u}) : Rel MaterialMem hierarchyClass a v ↔
    ∃ α, a = ordinalSet α ∧ v = V α := by
  simp [rel_material,hierarchyClass,ZFSet.pair_inj]

private theorem mem_V_iff (x : ZFSet.{u}) (α : Ordinal.{u}) : x ∈ V α ↔ ∃ β < α, x ⊆ V β := by
  rw [V,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z,hz,hx⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ⟨i.val,i.prop,ZFSet.mem_powerset.1 hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,ZFSet.mem_range.2 ⟨⟨i,hi⟩,rfl⟩,ZFSet.mem_powerset.2 hx⟩

/-- The internal hierarchy of every material GBC class expansion agrees at all ordinals with V. -/
theorem hierarchy_eq {H : Set ZFSet.{u}} (h : CumulativeHierarchy MaterialMem H) : H = hierarchyClass := by
  have hv (α : Ordinal.{u}) : ∀ z, Rel MaterialMem H (ordinalSet α) z → z = V α := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro z hz
      apply ZFSet.ext
      intro y
      rw [mem_V_iff]
      constructor
      · intro hy
        obtain ⟨i,hi,w,hw,hy'⟩ := (h.step _ ((ordinalIn_material _).2 (isOrdinal_ordinalSet α)) _ hz y).1 hy
        obtain ⟨β,hβ,rfl⟩ := mem_ordinalSet_iff.1 hi
        exact ⟨β,hβ,ih _ hβ _ hw ▸ hy'⟩
      · rintro ⟨β,hβ,hy⟩
        obtain ⟨w,hw,_⟩ := h.total (ordinalSet β) ((ordinalIn_material _).2 (isOrdinal_ordinalSet β))
        exact (h.step _ ((ordinalIn_material _).2 (isOrdinal_ordinalSet α)) _ hz y).2
          ⟨_,ordinalSet_mem_iff.2 hβ,w,hw,ih _ hβ _ hw ▸ hy⟩
  ext p
  constructor
  · intro hp
    obtain ⟨a,y,ha,e⟩ := h.domain p hp
    obtain ⟨α,rfl⟩ := isOrdinal_iff.1 ((ordinalIn_material _).1 ha)
    exact ⟨α,((orderedPair_material _ _ _).1 e).trans (congrArg _ (hv _ _ ⟨p,hp,e⟩))⟩
  · rintro ⟨α,rfl⟩
    obtain ⟨z,hz,_⟩ := h.total (ordinalSet α) ((ordinalIn_material _).2 (isOrdinal_ordinalSet α))
    obtain rfl := hv α z hz
    exact (rel_material _ _ _).1 hz

theorem hierarchyClass_mem {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) : hierarchyClass ∈ classes := by
  obtain ⟨H,hH,hH'⟩ := h.cumulativeHierarchy
  exact hierarchy_eq hH' ▸ hH

end Cotorsion.GBC
