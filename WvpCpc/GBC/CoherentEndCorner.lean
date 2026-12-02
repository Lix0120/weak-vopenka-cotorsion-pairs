import WvpCpc.GBC.CoherentEndFixed

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X Y Z : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "S" => ring (h:=h) R G

def fixedMap (X : Fields M) (f : M) := h.restrict f (D.fixedCarrier X)
theorem fixedMap_value {x f : M} (mx : r x (D.fixedCarrier X)) : h.value (D.fixedMap X f) x=h.value f x := h.restrict_value _ mx

include A rr in
theorem fixedMap_mem {f x : M} (F : Linear h (S 0) X Y f) (mx : r x (D.fixedCarrier X)) : r (h.value f x) (D.fixedCarrier Y) := by
  obtain ⟨m,e⟩ := D.mem_fixed.1 mx
  exact D.mem_fixed.2 ⟨h.value_mem F.func m,(F.map_smul _ (D.e_mem A rr) _ m).symm.trans (congrArg (h.value f) e)⟩

include A rr in
theorem fixedMap_linear (B : RightModule h S X) {f : M} (F : Linear h (S 0) X Y f) :
    Linear h (R 0) (D.fixed X) (D.fixed Y) (D.fixedMap X f) := by
  let K := D.fixed_module A rr B
  refine ⟨h.restrict_function (fun _ mx => D.fixedMap_mem A rr F mx),?_,?_⟩
  · intro x mx y my
    rw [D.fixedMap_value (h.bin_mem K.add_func mx my),D.fixed_add mx my,F.map_add _ (D.mem_fixed.1 mx).1 _ (D.mem_fixed.1 my).1,
      D.fixedMap_value mx,D.fixedMap_value my,D.fixed_add (D.fixedMap_mem A rr F mx) (D.fixedMap_mem A rr F my)]
  · intro s ms x mx
    rw [D.fixedMap_value (h.bin_mem K.smul_func ms mx),D.fixed_smul ms mx,F.map_smul _ (D.scalar_mem A rr ms) _ (D.mem_fixed.1 mx).1,
      D.fixedMap_value mx,D.fixed_smul ms (D.fixedMap_mem A rr F mx)]

include A rr in
theorem fixed_exact (B : RightModule h S X) (C : RightModule h S Y) {j p : M} (E : ExactSequence h (S 0) X Y Z j p) :
    ExactSequence h (R 0) (D.fixed X) (D.fixed Y) (D.fixed Z) (D.fixedMap X j) (D.fixedMap Y p) := by
  refine ⟨D.fixedMap_linear A rr B E.left,D.fixedMap_linear A rr C E.right,?_,?_,?_⟩
  · intro x mx y my eq
    exact E.injective _ (D.mem_fixed.1 mx).1 _ (D.mem_fixed.1 my).1 ((D.fixedMap_value mx).symm.trans (eq.trans (D.fixedMap_value my)))
  · intro z mz
    obtain ⟨y,my,ey⟩ := E.surjective z (D.mem_fixed.1 mz).1
    refine ⟨_,D.project_mem A rr C my,(D.fixedMap_value (D.project_mem A rr C my)).trans ?_⟩
    exact (E.right.map_smul _ (D.e_mem A rr) _ my).trans ((congrArg (h.bin (Z 3) D.e) ey).trans (D.mem_fixed.1 mz).2)
  · intro y my
    have ey := (D.mem_fixed.1 my).2
    have eqv := E.exact y (D.mem_fixed.1 my).1
    constructor
    · intro e
      obtain ⟨x,mx,ex⟩ := eqv.1 ((D.fixedMap_value my).symm.trans e)
      refine ⟨_,D.project_mem A rr B mx,(D.fixedMap_value (D.project_mem A rr B mx)).trans ?_⟩
      exact (E.left.map_smul _ (D.e_mem A rr) _ mx).trans ((congrArg (h.bin (Y 3) D.e) ex).trans ey)
    · rintro ⟨x,mx,ex⟩
      exact (D.fixedMap_value my).trans (eqv.2 ⟨_,(D.mem_fixed.1 mx).1,(D.fixedMap_value mx).symm.trans ex⟩)

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
