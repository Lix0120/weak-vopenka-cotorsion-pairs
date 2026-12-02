import WvpCpc.GBC.CoherentEndFixed
import WvpCpc.GBC.EndSections
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "Φ" => phi (h:=h) R G

def fromCode (X : Fields M) := h.table _ (h.classMap_second.comp h (D.from_class X)) h.emptySet (X 0)
theorem fromCode_value {x : M} (mx : r x (X 0)) : h.value (D.fromCode X) x=D.fromElement X x := by
  simp only [fromCode,h.table_val _ _ _ _ mx,Function.comp_apply,h.second_pair]

include A rr in
theorem from_mem (B : RightModule h R X) {x : M} (mx : r x (X 0)) : r (D.fromElement X x) (D.fixedCarrier (Φ X)) := by
  have m := mem_homs.2 (D.from_linear A rr B mx)
  exact D.mem_fixed.2 ⟨m,(action_eq (D.e_mem A rr) m).trans ((D.compose_scalar A rr B mx rr.one_mem).trans
    (congrArg (D.fromElement X) (B.one_smul _ mx)))⟩

include A rr in
theorem fromCode_linear (B : RightModule h R X) : Linear h (R 0) X (D.fixed (Φ X)) (D.fromCode X) := by
  obtain ⟨_,F,_⟩ := h.table_function (h.classMap_second.comp h (D.from_class X)) h.emptySet (X 0)
  refine ⟨h.IsFunction_of_values F (fun _ mx => (D.fromCode_value mx).symm ▸ D.from_mem A rr B mx),?_,?_⟩
  · intro x mx y my
    rw [D.fromCode_value (h.bin_mem B.add_func mx my),D.fromCode_value mx,D.fromCode_value my,
      D.fixed_add (D.from_mem A rr B mx) (D.from_mem A rr B my),D.from_add A rr B mx my]
  · intro s ms x mx
    rw [D.fromCode_value (h.bin_mem B.smul_func ms mx),D.fromCode_value mx,D.fixed_smul ms (D.from_mem A rr B mx)]
    exact (D.compose_scalar A rr B mx ms).symm.trans (action_eq (h:=h) (D.scalar_mem A rr ms) (mem_homs.2 (D.from_linear A rr B mx))).symm

include A rr in
theorem from_eval (B : RightModule h R X) {f : M} (mf : r f (D.fixedCarrier (Φ X))) : D.fromElement X (h.value f D.vector)=f := by
  obtain ⟨m,e⟩ := D.mem_fixed.1 mf
  exact (D.compose_from A rr B (mem_homs.1 m) (D.vector_mem rr)).symm.trans ((action_eq (D.e_mem A rr) m).symm.trans e)

include A rr in
theorem eval_iso (B : RightModule h R X) : ∃ g, Linear h (R 0) (D.fixed (Φ X)) X g ∧
    (∀ x, r x (X 0) → h.value g (h.value (D.fromCode X) x)=x) ∧
    ∀ f, r f (D.fixedCarrier (Φ X)) → h.value (D.fromCode X) (h.value g f)=f := by
  apply Linear.inverse B (D.fixed_module A rr (phi_module A B)) (D.fromCode_linear A rr B)
  · intro f mf
    have mx := h.value_mem (mem_homs.1 (D.mem_fixed.1 mf).1).func (D.vector_mem rr)
    exact ⟨_,mx,(D.fromCode_value mx).trans (D.from_eval A rr B mf)⟩
  · intro x mx y my eq
    exact (D.from_at_vector rr B mx).symm.trans ((congrArg (h.value · D.vector) ((D.fromCode_value mx).symm.trans (eq.trans (D.fromCode_value my)))).trans (D.from_at_vector rr B my))

include D A rr in
theorem size_le_phi (B : RightModule h R X) : CardLE h (X 0) (Φ X 0) :=
  CardLE.of_classMap (D.from_class X) (fun _ mx => mem_homs.2 (D.from_linear A rr B mx)) (fun _ mx _ my eq =>
    (D.from_at_vector rr B mx).symm.trans ((congrArg (h.value · D.vector) eq).trans (D.from_at_vector rr B my)))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
