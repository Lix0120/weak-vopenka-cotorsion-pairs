import WvpCpc.Triangular
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Notation
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Cotorsion.Triangular
open Matrix

variable (R : Type*) [Ring R]

/-- The upper triangular three-by-three matrices over `R`. -/
def upper : Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | M.BlockTriangular id}
  zero_mem' := fun _ _ _ => rfl
  one_mem' := Matrix.blockTriangular_one
  add_mem' := fun h k => h.add k
  neg_mem' := fun h => h.neg
  mul_mem' := fun h k => h.mul k

private theorem below (M : upper R) {i j : Fin 3} (h : j < i) : M.val i j = 0 := M.property h

/-- Delete the (0,2) entry. -/
def forgetCorner : upper R →+* Triangular R where
  toFun M := ⟨M.val 0 0, M.val 1 1, M.val 2 2, M.val 0 1, M.val 1 2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' M N := by
    have h10 : (1 : Fin 3) > 0 := by decide
    have h20 : (2 : Fin 3) > 0 := by decide
    have h21 : (2 : Fin 3) > 1 := by decide
    ext <;> simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ, below R M h10,
      below R M h20, below R M h21, below R N h10, below R N h20, below R N h21]

private def representative (a : Triangular R) : upper R :=
  ⟨!![a.r00, a.r01, 0; 0, a.r11, a.r12; 0, 0, a.r22], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) hij)⟩

/-- The kernel consists exactly of matrices supported at (0,2). -/
theorem mem_ker_forgetCorner (M : upper R) :
    M ∈ RingHom.ker (forgetCorner R) ↔
      ∀ i j : Fin 3, (i,j) ≠ (0,2) → M.val i j = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h i j hij
    have h00 := congrArg Triangular.r00 h
    have h11 := congrArg Triangular.r11 h
    have h22 := congrArg Triangular.r22 h
    have h01 := congrArg Triangular.r01 h
    have h12 := congrArg Triangular.r12 h
    fin_cases i <;> fin_cases j <;> first
      | exact h00 | exact h11 | exact h22 | exact h01 | exact h12
      | exact (hij rfl).elim | exact below R M (by decide)
  · intro h
    apply Triangular.ext <;> exact h _ _ (by decide)

/-- The quotient of the upper triangular matrices by the (0,2) ideal. -/
def quotientEquiv : (upper R ⧸ RingHom.ker (forgetCorner R)) ≃+* Triangular R :=
  RingHom.quotientKerEquivOfRightInverse (g := representative R) (fun _ => rfl)

end Cotorsion.Triangular
