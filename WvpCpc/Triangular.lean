import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Hom.Defs

namespace Cotorsion

/-- The five entries of an upper triangular three-by-three matrix modulo its (0,2) entry. -/
@[ext] structure Triangular (R : Type*) where
  r00 : R
  r11 : R
  r22 : R
  r01 : R
  r12 : R

namespace Triangular

variable {R : Type*} [Ring R]

@[simps] instance : Zero (Triangular R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
@[simps] instance : One (Triangular R) := ⟨⟨1, 1, 1, 0, 0⟩⟩
@[simps] instance : Add (Triangular R) := ⟨fun a b =>
  ⟨a.r00 + b.r00, a.r11 + b.r11, a.r22 + b.r22, a.r01 + b.r01, a.r12 + b.r12⟩⟩
@[simps] instance : Neg (Triangular R) := ⟨fun a => ⟨-a.r00, -a.r11, -a.r22, -a.r01, -a.r12⟩⟩
@[simps] instance : Mul (Triangular R) := ⟨fun a b =>
  ⟨a.r00 * b.r00, a.r11 * b.r11, a.r22 * b.r22,
    a.r00 * b.r01 + a.r01 * b.r11, a.r11 * b.r12 + a.r12 * b.r22⟩⟩

instance : Ring (Triangular R) := by
  apply Ring.ofMinimalAxioms <;> intros <;> ext <;>
    simp [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]

/-- The scalar diagonal. -/
def diag : R →+* Triangular R where
  toFun r := ⟨r, r, r, 0, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

def e₀₀ : Triangular R := ⟨1, 0, 0, 0, 0⟩
def e₁₁ : Triangular R := ⟨0, 1, 0, 0, 0⟩
def e₂₂ : Triangular R := ⟨0, 0, 1, 0, 0⟩
def e₀₁ : Triangular R := ⟨0, 0, 0, 1, 0⟩
def e₁₂ : Triangular R := ⟨0, 0, 0, 0, 1⟩

theorem e₀₁_mul_e₁₂ : (e₀₁ : Triangular R) * e₁₂ = 0 := by
  ext <;> simp [e₀₁, e₁₂]

end Triangular
end Cotorsion
