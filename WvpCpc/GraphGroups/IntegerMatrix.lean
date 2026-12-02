import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Basic

namespace Cotorsion.IntegerMatrix
universe u v w k l
variable {I : Type u} {J : Type v} {U : Type w} {K : Type k} [AddCommGroup K] {L : Type l} [AddCommGroup L]

/-- The action of an integral matrix with finite columns on finitely supported vectors over an
abelian group. -/
noncomputable def apply (f : (I →₀ ℤ) →+ (J →₀ ℤ)) : (I →₀ K) →+ (J →₀ K) :=
  Finsupp.liftAddHom fun i =>
    { toFun x := Finsupp.mapRange (fun z : ℤ => z • x) (zero_smul _ _) (f (Finsupp.single i 1))
      map_zero' := by ext; simp
      map_add' a b := by ext; simp [smul_add] }

theorem apply_single (f : (I →₀ ℤ) →+ (J →₀ ℤ)) (i : I) (x : K) :
    apply f (Finsupp.single i x) = Finsupp.mapRange (fun z : ℤ => z • x) (zero_smul _ _) (f (Finsupp.single i 1)) := by
  change (Finsupp.single i x).sum _ = _
  exact Finsupp.sum_single_index (map_zero (_ : K →+ (J →₀ K)))

/-- The action of an integer matrix commutes with an additive change of coordinates. -/
theorem natural (f : (I →₀ ℤ) →+ (J →₀ ℤ)) (g : K →+ L) (x : I →₀ K) :
    Finsupp.mapRange.addMonoidHom g (apply f x) = apply f (Finsupp.mapRange.addMonoidHom g x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy]
  | hsingle i x =>
    rw [apply_single]
    change Finsupp.mapRange g g.map_zero _ = apply f (Finsupp.mapRange g g.map_zero (Finsupp.single i x))
    rw [Finsupp.mapRange_single,apply_single]
    ext j
    exact g.map_zsmul _ _

@[simp] theorem apply_int (f : (I →₀ ℤ) →+ (J →₀ ℤ)) (x : I →₀ ℤ) : apply f x = f x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy]
  | hsingle i v =>
    rw [apply_single]
    have e : Finsupp.single i v = v • Finsupp.single i (1 : ℤ) := by simp [Finsupp.smul_single]
    rw [e,map_zsmul]
    ext j
    simp [zsmul_eq_mul,mul_comm]

theorem apply_comp (f : (I →₀ ℤ) →+ (J →₀ ℤ)) (g : (J →₀ ℤ) →+ (U →₀ ℤ)) (x : I →₀ K) :
    apply (g.comp f) x = apply g (apply f x) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy]
  | hsingle i v =>
    rw [apply_single,apply_single]
    let ev := zmultiplesHom K v
    exact (by simpa only [apply_int] using natural g ev (f (Finsupp.single i 1)))

theorem apply_id (x : I →₀ K) : apply (AddMonoidHom.id (I →₀ ℤ)) x = x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy]
  | hsingle i x => rw [apply_single]; simp [Finsupp.mapRange_single]

theorem apply_add (f g : (I →₀ ℤ) →+ (J →₀ ℤ)) (x : I →₀ K) :
    apply (f+g) x = apply f x + apply g x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx,hy,add_add_add_comm]
  | hsingle i v =>
    rw [apply_single,apply_single,apply_single]
    ext j
    simp [add_smul]

end Cotorsion.IntegerMatrix
