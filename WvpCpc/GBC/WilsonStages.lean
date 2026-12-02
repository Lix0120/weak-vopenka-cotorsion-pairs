import WvpCpc.GBC.WilsonRank
import WvpCpc.GBC.ClassSeparation

namespace Cotorsion.GBC.Wilson.RankData
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (V : RankData h)
noncomputable section

theorem level_mono {a b : M} (ob : OrdinalIn r b) (ab : r a b ∨ a = b) : SubsetOf r (V.level a) (V.level b) := by
  rcases ab with ab | rfl
  · exact fun x hx => (V.mem_level ob).2 (ob.1 _ ab _ ((V.mem_level (Model.ordinal_mem ob ab)).1 hx))
  · exact fun _ => id

theorem level_transitive {a : M} (oa : OrdinalIn r a) : TransitiveSet r (V.level a) :=
  fun _ hx _ hy => (V.mem_level oa).2 (oa.1 _ ((V.mem_level oa).1 hx) _ (V.rank_mem hy))

def cut {C : Set M} (hc : C ∈ classes) (a : M) := h.classSection (h.classMap_second.preimage h hc) h.emptySet (V.level a)

theorem mem_cut {C : Set M} (hc : C ∈ classes) {a x : M} : r x (V.cut hc a) ↔ r x (V.level a) ∧ x ∈ C := by
  simp [cut,h.mem_classSection]

theorem cut_sub {C : Set M} (hc : C ∈ classes) (a : M) : SubsetOf r (V.cut hc a) (V.level a) := fun _ hx => ((V.mem_cut hc).1 hx).1
theorem cut_class {C : Set M} (hc : C ∈ classes) : h.ClassMap (V.cut hc) := h.classMap_classSection _ (h.classMap_const _) V.level_class

theorem cut_inter {C : Set M} (hc : C ∈ classes) {a b : M} (ob : OrdinalIn r b) (ab : r a b ∨ a = b) :
    h.interSet (V.cut hc b) (V.level a) = V.cut hc a := by
  apply h.extensional
  intro x
  rw [h.mem_interSet,V.mem_cut,V.mem_cut]
  exact ⟨fun ⟨⟨_,c⟩,a⟩ => ⟨a,c⟩,fun ⟨a,c⟩ => ⟨⟨V.level_mono ob ab _ a,c⟩,a⟩⟩

end
end Cotorsion.GBC.Wilson.RankData
