import WvpCpc.GBC.CoherentEndCornerAction

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G Z X : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "S" => ring (h:=h) R G
local notation "Φ" => phi (h:=h) R G

def liftValue (Z : Fields M) (f z : M) := h.table _ ((h.classMap_const f).apply h (D.atVector_class Z)) z (G 0)
theorem liftValue_class (Z : Fields M) (f : M) : h.ClassMap (D.liftValue Z f) :=
  ((h.classMap_const f).apply h (D.atVector_class Z)).table h (h.classMap_const _)
theorem liftValue_value {f z v : M} (mv : r v (G 0)) : h.value (D.liftValue Z f z) v=h.value f (D.atVector Z z v) := by
  simp only [liftValue,h.table_val _ _ _ _ mv,h.first_pair,h.second_pair]

variable (B : RightModule h (ring (h:=h) R G) Z) (C : RightModule h R X) {f : M} (F : Linear h (R 0) (D.fixed Z) X f)
include A rr B F in
theorem liftValue_linear {z : M} (mz : r z (Z 0)) : Linear h (R 0) G X (D.liftValue Z f z) := by
  obtain ⟨_,ff,_⟩ := h.table_function ((h.classMap_const f).apply h (D.atVector_class Z)) z (G 0)
  refine ⟨h.IsFunction_of_values ff (fun _ mv => (D.liftValue_value mv).symm ▸ h.value_mem F.func (D.atVector_mem A rr B mz mv)),?_,?_⟩
  · intro v mv w mw
    rw [D.liftValue_value (h.bin_mem A.add_func mv mw),D.atVector_add A rr B mz mv mw,
      F.map_add _ (D.atVector_mem A rr B mz mv) _ (D.atVector_mem A rr B mz mw),D.liftValue_value mv,D.liftValue_value mw]
  · intro s ms v mv
    rw [D.liftValue_value (h.bin_mem A.smul_func ms mv),D.atVector_scale A rr B mz mv ms,
      F.map_smul _ ms _ (D.atVector_mem A rr B mz mv),D.liftValue_value mv]

include A rr B C F in
theorem lift_to_phi : ∃ t, Linear h (S 0) Z (Φ X) t ∧
    ∀ z, r z (Z 0) → ∀ v, r v (G 0) → h.value (h.value t z) v=h.value f (D.atVector Z z v) := by
  obtain ⟨_,t,ft,ev,_⟩ := (D.liftValue_class Z f).onSet h (Z 0)
  have ft' : IsFunction r (Z 0) (Φ X 0) t := h.IsFunction_of_values ft (fun z mz => (ev z mz).symm ▸ mem_homs.2 (D.liftValue_linear A rr B F mz))
  have entry {z v : M} (mz : r z (Z 0)) (mv : r v (G 0)) : h.value (h.value t z) v=h.value f (D.atVector Z z v) :=
    (congrArg (h.value · v) (ev _ mz)).trans (D.liftValue_value mv)
  have fn {z : M} (mz : r z (Z 0)) := (mem_homs.1 (h.value_mem ft' mz)).func
  let P := phi_module A C
  refine ⟨t,⟨ft',?_,?_⟩,fun _ mz _ mv => entry mz mv⟩
  · intro z mz w mw
    have mzw := h.bin_mem B.add_func mz mw
    have m := h.bin_mem P.add_func (h.value_mem ft' mz) (h.value_mem ft' mw)
    apply h.function_ext (fn mzw) (mem_homs.1 m).func
    intro v mv
    have e : h.bin (Φ X 2) (h.value t z) (h.value t w)=sumMap (h:=h) (G 0) (X 2) (h.value t z) (h.value t w) := addition_eq (h.value_mem ft' mz) (h.value_mem ft' mw)
    rw [entry mzw mv,D.atVector_source_add A rr B mz mw mv,F.map_add _ (D.atVector_mem A rr B mz mv) _ (D.atVector_mem A rr B mw mv),e,sumMap_value _ mv,entry mz mv,entry mw mv]
  · intro s ms z mz
    have msz := h.bin_mem B.smul_func ms mz
    have m := h.bin_mem P.smul_func ms (h.value_mem ft' mz)
    have U : Linear h (R 0) G G s := mem_homs.1 ms
    apply h.function_ext (fn msz) (mem_homs.1 m).func
    intro v mv
    have e : h.bin (Φ X 3) s (h.value t z)=h.compose s (h.value t z) := action_eq ms (h.value_mem ft' mz)
    rw [entry msz mv,D.atVector_source_scale A rr B mz ms mv,e,h.compose_value U.func mv,entry mz (h.value_mem U.func mv)]

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
