import WvpCpc.GBC.CoherentEndFixed

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G Z : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "S" => ring (h:=h) R G

def atVector (Z : Fields M) (z v : M) := h.bin (Z 3) (D.fromElement G v) z
theorem atVector_class (Z : Fields M) : h.ClassMap (fun p=>D.atVector Z (h.first p) (h.second p)) :=
  ((h.classMap_const (Z 3)).apply h (h.classMap_second.comp h (D.from_class G))).apply h h.classMap_first

include A rr in
theorem rank_mem {v : M} (mv : r v (G 0)) : r (D.fromElement G v) (endSet (h:=h) R G) := mem_homs.2 (D.from_linear A rr A mv)

variable (B : RightModule h (ring (h:=h) R G) Z)
include A rr B in
theorem atVector_mem {z v : M} (mz : r z (Z 0)) (mv : r v (G 0)) : r (D.atVector Z z v) (D.fixedCarrier Z) := by
  have m := D.rank_mem A rr mv
  refine (D.mem_fixed (Z:=Z)).2 ⟨h.bin_mem B.smul_func m mz,?_⟩
  unfold atVector
  rw [← B.mul_smul D.e (D.e_mem A rr) (D.fromElement G v) m z mz,D.rank_mul_e A rr mv]

include A rr B in
theorem atVector_add {z v w : M} (mz : r z (Z 0)) (mv : r v (G 0)) (mw : r w (G 0)) :
    D.atVector Z z (h.bin (G 2) v w)=h.bin (D.fixed Z 2) (D.atVector Z z v) (D.atVector Z z w) := by
  rw [D.fixed_add (D.atVector_mem A rr B mz mv) (D.atVector_mem A rr B mz mw)]
  unfold atVector
  have eq : D.fromElement G (h.bin (G 2) v w)=h.bin (S 3) (D.fromElement G v) (D.fromElement G w) := D.from_add A rr A mv mw
  rw [eq,B.add_smul _ (D.rank_mem A rr mv) _ (D.rank_mem A rr mw) _ mz]

include A rr B in
theorem atVector_scale {z v s : M} (mz : r z (Z 0)) (mv : r v (G 0)) (ms : r s (R 0)) :
    D.atVector Z z (h.bin (G 3) s v)=h.bin (D.fixed Z 3) s (D.atVector Z z v) := by
  have ma := D.scalar_mem A rr ms
  have mr := D.rank_mem A rr mv
  have eq : D.fromElement G (h.bin (G 3) s v)=h.bin (S 4) (D.fromElement G v) (D.scalar s) :=
    (D.compose_scalar A rr A mv ms).symm.trans (multiplication_eq (h:=h) (E:=endSet (h:=h) R G) mr ma).symm
  rw [D.fixed_smul ms (D.atVector_mem A rr B mz mv)]
  unfold atVector
  rw [eq,B.mul_smul (D.scalar s) ma (D.fromElement G v) mr z mz]

include A rr B in
theorem atVector_source_add {z w v : M} (mz : r z (Z 0)) (mw : r w (Z 0)) (mv : r v (G 0)) :
    D.atVector Z (h.bin (Z 2) z w) v=h.bin (D.fixed Z 2) (D.atVector Z z v) (D.atVector Z w v) :=
  (B.smul_add (D.fromElement G v) (D.rank_mem A rr mv) z mz w mw).trans (D.fixed_add (D.atVector_mem A rr B mz mv) (D.atVector_mem A rr B mw mv)).symm

include A rr B in
theorem atVector_source_scale {z s v : M} (mz : r z (Z 0)) (ms : r s (S 0)) (mv : r v (G 0)) :
    D.atVector Z (h.bin (Z 3) s z) v=D.atVector Z z (h.value s v) := by
  have m := D.rank_mem A rr mv
  have es : h.bin (S 4) s (D.fromElement G v)=D.fromElement G (h.value s v) :=
    (multiplication_eq (h:=h) (E:=endSet (h:=h) R G) ms m).trans (D.compose_from A rr A (mem_homs.1 ms) mv)
  unfold atVector
  rw [← B.mul_smul (D.fromElement G v) m s ms z mz,es]

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
