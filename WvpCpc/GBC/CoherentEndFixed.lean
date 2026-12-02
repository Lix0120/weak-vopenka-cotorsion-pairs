import WvpCpc.GBC.CoherentEndRankOne

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G Z : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "S" => ring (h:=h) R G

def fixedCarrier (Z : Fields M) := equalizerCarrier h (Z 0) (h.value (Z 3) D.e) (h.identity (Z 0))
theorem mem_fixed {x : M} : r x (D.fixedCarrier Z) ↔ r x (Z 0) ∧ h.bin (Z 3) D.e x=x := by
  rw [fixedCarrier,mem_equalizer h]
  exact and_congr_right (fun m => by rw [h.identity_value m]; rfl)
def fixedScalar (Z : Fields M) := operation (R 0) (D.fixedCarrier Z)
  (((h.classMap_const (Z 3)).apply h (h.classMap_first.comp h D.scalar_class)).apply h h.classMap_second)
def fixed (Z : Fields M) : Fields M := ![D.fixedCarrier Z,Z 1,h.restrictBin (Z 2) (D.fixedCarrier Z) (D.fixedCarrier Z),D.fixedScalar Z]
theorem fixed_add {x y : M} (mx : r x (D.fixedCarrier Z)) (my : r y (D.fixedCarrier Z)) :
    h.bin (D.fixed Z 2) x y=h.bin (Z 2) x y := h.restrictBin_value _ mx my
theorem fixed_smul {s x : M} (ms : r s (R 0)) (mx : r x (D.fixedCarrier Z)) :
    h.bin (D.fixed Z 3) s x=h.bin (Z 3) (D.scalar s) x := by
  have ev := operation_value (((h.classMap_const (Z 3)).apply h (h.classMap_first.comp h D.scalar_class)).apply h h.classMap_second) ms mx
  simpa only [Function.comp_apply,h.first_pair,h.second_pair] using ev

include A rr in
theorem mul_e {s : M} (ms : r s (R 0)) : h.bin (S 4) (D.scalar s) D.e=D.scalar s :=
  (D.scalar_mul A rr ms rr.one_mem).symm.trans (congrArg D.scalar (rr.mul_one _ ms))

include A rr in
theorem rank_mul_e {v : M} (mv : r v (G 0)) : h.bin (S 4) (D.fromElement G v) D.e=D.fromElement G v :=
  (multiplication_eq (mem_homs.2 (D.from_linear A rr A mv)) (D.e_mem A rr)).trans
    ((D.compose_scalar A rr A mv rr.one_mem).trans (congrArg (D.fromElement G) (A.one_smul _ mv)))

include A rr in
theorem project_mem (B : RightModule h S Z) {x : M} (mx : r x (Z 0)) : r (h.bin (Z 3) D.e x) (D.fixedCarrier Z) := by
  have me := D.e_mem A rr
  exact D.mem_fixed.2 ⟨h.bin_mem B.smul_func me mx,(B.mul_smul _ me _ me _ mx).symm.trans
    (congrArg (fun t=>h.bin (Z 3) t x) (D.mul_e A rr rr.one_mem))⟩

include A rr in
theorem fixed_module (B : RightModule h S Z) : RightModule h R (D.fixed Z) := by
  let F := D.fixedCarrier Z
  have me := D.e_mem A rr
  have m {x : M} (mx : r x F) := (D.mem_fixed.1 mx).1
  have valid {x : M} (mx : r x F) := (D.mem_fixed.1 mx).2
  have mz : r (Z 1) F := D.mem_fixed.2 ⟨B.zero_mem,B.smul_zero _ me⟩
  have add {x y : M} (mx : r x F) (my : r y F) : r (h.bin (Z 2) x y) F :=
    D.mem_fixed.2 ⟨h.bin_mem B.add_func (m mx) (m my),(B.smul_add _ me _ (m mx) _ (m my)).trans (congrArg₂ (h.bin (Z 2)) (valid mx) (valid my))⟩
  have scale {s x : M} (ms : r s (R 0)) (mx : r x F) : r (h.bin (Z 3) (D.scalar s) x) F :=
    D.mem_fixed.2 ⟨h.bin_mem B.smul_func (D.scalar_mem A rr ms) (m mx),(B.mul_smul _ me _ (D.scalar_mem A rr ms) _ (m mx)).symm.trans (congrArg (fun t => h.bin (Z 3) t x) (D.mul_e A rr ms))⟩
  have fa : IsFunction r F (h.functions F F) (D.fixed Z 2) := h.restrictBin_function (fun _ mx _ my => add mx my)
  have fs : IsFunction r (R 0) (h.functions F F) (D.fixed Z 3) := by
    apply operation_func (((h.classMap_const (Z 3)).apply h (h.classMap_first.comp h D.scalar_class)).apply h h.classMap_second)
    intro s ms x mx
    simpa only [h.first_pair,h.second_pair,Function.comp_apply] using scale ms mx
  have am {x y : M} (mx : r x F) (my : r y F) := h.bin_mem fa mx my
  have sm {s x : M} (ms : r s (R 0)) (mx : r x F) := h.bin_mem fs ms mx
  refine ⟨⟨mz,fa,?_,?_,?_,?_⟩,fs,?_,?_,?_,?_,?_,?_⟩
  · intro x mx y my w mw
    rw [D.fixed_add (am mx my) mw,D.fixed_add mx my,D.fixed_add mx (am my mw),D.fixed_add my mw,B.assoc _ (m mx) _ (m my) _ (m mw)]
  · exact fun _ mx => (D.fixed_add mz mx).trans (B.zero_add _ (m mx))
  · intro x mx
    obtain ⟨y,my,ey⟩ := B.inverse x (m mx)
    refine ⟨_,D.project_mem A rr B my,(D.fixed_add (D.project_mem A rr B my) mx).trans ?_⟩
    exact (congrArg (h.bin (Z 2) (h.bin (Z 3) D.e y)) (valid mx).symm).trans
      ((B.smul_add _ me _ my _ (m mx)).symm.trans ((congrArg (h.bin (Z 3) D.e) ey).trans (B.smul_zero _ me)))
  · exact fun _ mx _ my => (D.fixed_add mx my).trans ((B.comm _ (m mx) _ (m my)).trans (D.fixed_add my mx).symm)
  · exact fun _ mx => (D.fixed_smul rr.one_mem mx).trans (valid mx)
  · intro s ms t mt x mx
    rw [D.fixed_smul (h.bin_mem rr.mul_func mt ms) mx,D.scalar_mul A rr mt ms,D.fixed_smul ms (sm mt mx),D.fixed_smul mt mx,
      B.mul_smul _ (D.scalar_mem A rr ms) _ (D.scalar_mem A rr mt) _ (m mx)]
  · intro s ms x mx y my
    rw [D.fixed_smul ms (am mx my),D.fixed_add mx my,D.fixed_add (sm ms mx) (sm ms my),D.fixed_smul ms mx,D.fixed_smul ms my,
      B.smul_add _ (D.scalar_mem A rr ms) _ (m mx) _ (m my)]
  · exact fun _ ms => (D.fixed_smul ms mz).trans (B.smul_zero _ (D.scalar_mem A rr ms))
  · intro s ms t mt x mx
    rw [D.fixed_smul (h.bin_mem rr.add_func ms mt) mx,D.scalar_add A rr ms mt,D.fixed_add (sm ms mx) (sm mt mx),D.fixed_smul ms mx,D.fixed_smul mt mx,
      B.add_smul _ (D.scalar_mem A rr ms) _ (D.scalar_mem A rr mt) _ (m mx)]
  · exact fun x mx => (D.fixed_smul rr.zero_mem mx).trans ((congrArg (fun t=>h.bin (Z 3) t x) (D.scalar_zero A rr)).trans (B.zero_smul _ (m mx)))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
