import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Abelian

namespace Cotorsion.Transfer
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The kernel computation for `Fj` in Lemma 4.2.
If `a, d ≫ p` is exact and `a ≫ d = 0`, the image of `d` meets `ker p` in zero. -/
theorem mono_to_cokernel {B T Q P Y : C} (j : B ⟶ T) (p : T ⟶ Y) (a : P ⟶ Q) (d : Q ⟶ T)
    [Mono j] (wj : j ≫ p = 0) (wa : a ≫ d = 0)
    (he : (ShortComplex.mk a (d ≫ p) (by rw [← assoc, wa, zero_comp])).Exact) :
    Mono (j ≫ cokernel.π d) := by
  let b := cokernel.desc a d wa
  have hb : (cokernel.π a) ≫ b = d := cokernel.π_desc _ _ _
  have hbp : b ≫ p = cokernel.desc a (d ≫ p) (by rw [← assoc, wa, zero_comp]) :=
    (cancel_epi (cokernel.π a)).mp (by simp [b])
  haveI : Mono (b ≫ p) := by rw [hbp]; exact ShortComplex.exact_iff_mono_cokernel_desc _ |>.mp he
  haveI : Mono b := mono_of_mono b p
  have hdq : d ≫ cokernel.π b = 0 := by rw [← hb, assoc, cokernel.condition, comp_zero]
  apply Preadditive.mono_of_cancel_zero
  intro X x hx
  have hq : (x ≫ j) ≫ cokernel.π b = 0 := by
    rw [← cokernel.π_desc d _ hdq, ← assoc, assoc x j (cokernel.π d), hx, zero_comp]
  let y := Abelian.monoLift b (x ≫ j) hq
  have hy : y ≫ b = x ≫ j := Abelian.monoLift_comp _ _ _
  have hy₀ : y = 0 := (cancel_mono (b ≫ p)).mp (by rw [← assoc, hy, assoc, wj, comp_zero, zero_comp])
  exact (cancel_mono j).mp (by rw [← hy, hy₀, zero_comp, zero_comp])

end Cotorsion.Transfer
