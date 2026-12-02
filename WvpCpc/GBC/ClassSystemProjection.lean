import WvpCpc.GBC.ClassSystemSection
import WvpCpc.GBC.WilsonProjectionLaws

namespace Cotorsion.GBC.InternalModule.OrdinalSystem
open Diagram Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} (T : OrdinalSystem h R)
noncomputable section

theorem projection_law {κ : M} (ok : OrdinalIn r κ) (D : M) :
    ProjectionLaw h D (TowerHistory.history h (R 0) T.record_class κ) κ (R 0) (T.obj κ) (T.row κ) := by
  intro b bk Y _ row _ entry
  obtain ⟨b',_,e⟩ := (TowerHistory.mem_history h (R 0) T.record_class).1 entry
  obtain ⟨rfl,records⟩ := h.opair_inj e
  obtain ⟨fields,rfl⟩ := h.opair_inj (h.opair_inj records).2
  obtain rfl := InternalModule.code_injective h fields
  rw [T.row_value bk]
  refine ⟨T.linear _ _ ok (Or.inl bk),?_⟩
  intro i ib y hy
  rw [T.row_value ib,T.row_value (ok.1 _ bk _ ib)]
  exact T.comp _ _ _ ok (Or.inl bk) (Or.inl ib) y hy

end
end Cotorsion.GBC.InternalModule.OrdinalSystem
