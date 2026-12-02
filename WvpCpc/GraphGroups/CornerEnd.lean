import WvpCpc.GraphGroups.CornerGroup
import WvpCpc.GraphGroups.IntegerMatrix
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace Cotorsion.CornerGroup
open MvPolynomial
universe u v
variable {A : Type u} [Ring A] {I : Type v} (b : Basis I ℤ A)

private noncomputable def matrix (a : A) : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  b.repr.toLinearMap.toAddMonoidHom.comp ((AddMonoidHom.mulLeft a).comp
    b.repr.symm.toLinearMap.toAddMonoidHom)

private def coeffHom (d : Var A →₀ ℕ) : MvPolynomial (Var A) ℤ →+ ℤ :=
  { toFun := coeff d, map_zero' := coeff_zero d, map_add' := fun _ _ => coeff_add d _ _ }

private theorem coeff_matrix (a : A) (d : Var A →₀ ℕ) (p : I →₀ MvPolynomial (Var A) ℤ) :
    coeffA b d (IntegerMatrix.apply (matrix b a) p) = a * coeffA b d p := by
  have e := IntegerMatrix.natural (matrix b a) (coeffHom d) p
  rw [IntegerMatrix.apply_int] at e
  change b.repr.symm ((Finsupp.mapRange.addMonoidHom (coeffHom d)) _) = _
  rw [e]
  exact b.repr.symm_apply_apply _

private theorem matrix_mem (a : A) {p : I →₀ MvPolynomial (Var A) ℤ} (hp : p ∈ polynomials b) :
    IntegerMatrix.apply (matrix b a) p ∈ polynomials b := by
  refine ⟨⟨?_,fun _ => trivial⟩,?_⟩
  · intro i d hd
    have hz : Finsupp.mapRange.addMonoidHom (coeffHom d) p = 0 := Finsupp.ext (fun j => hp.1.1 j d hd)
    have eq := IntegerMatrix.natural (matrix b a) (coeffHom d) p
    rw [hz,map_zero] at eq
    exact DFunLike.congr_fun eq i
  · intro r
    rw [coeff_matrix,coeff_matrix,hp.2 r,mul_assoc]

noncomputable def coordinates (w : Var A → ℤ_[2]) : group b w →+ (I →₀ ℤ_[2]) where
  toFun x := Finsupp.ofSupportFinite x.1 (Padic.finite_support w _ ⟨x.1,group_le b w x.2⟩)
  map_zero' := Finsupp.ext fun _ => rfl
  map_add' _ _ := Finsupp.ext fun _ => rfl

@[simp] theorem coordinates_apply (w : Var A → ℤ_[2]) (x : group b w) (i : I) :
    coordinates b w x i = x.1 i := rfl

/-- Left multiplication by a preserves the 2-saturated group M. -/
noncomputable def action (w : Var A → ℤ_[2]) (a : A) : group b w →+ group b w where
  toFun x := ⟨⇑(IntegerMatrix.apply (matrix b a) (coordinates b w x)),by
    obtain ⟨n,p,hp,ep⟩ := x.2
    let g := (aeval (R := ℤ) w).toRingHom.toAddMonoidHom
    have he : Finsupp.mapRange.addMonoidHom g p = (2^n : ℕ) • coordinates b w x :=
      Finsupp.ext (fun i => congrFun ep i)
    refine ⟨n,IntegerMatrix.apply (matrix b a) p,matrix_mem b a hp,funext fun i => ?_⟩
    have eq := IntegerMatrix.natural (matrix b a) g p
    rw [he,map_nsmul] at eq
    exact DFunLike.congr_fun eq i⟩
  map_zero' := Subtype.ext (funext fun i => DFunLike.congr_fun (by rw [map_zero,map_zero] :
    IntegerMatrix.apply (matrix b a) (coordinates b w 0) = 0) i)
  map_add' x y := Subtype.ext (funext fun i => DFunLike.congr_fun (by rw [map_add,map_add] :
    IntegerMatrix.apply (matrix b a) (coordinates b w (x+y)) = _) i)

theorem action_integer (w : Var A → ℤ_[2]) (a x : A) :
    action b w a (integer b w x) = integer b w (a*x) := by
  let g := (Int.castRingHom ℤ_[2]).toAddMonoidHom
  have eq := IntegerMatrix.natural (matrix b a) g (b.repr x)
  rw [IntegerMatrix.apply_int] at eq
  apply Subtype.ext
  funext i
  have ev : coordinates b w (integer b w x) = Finsupp.mapRange.addMonoidHom g (b.repr x) := Finsupp.ext fun _ => rfl
  change IntegerMatrix.apply (matrix b a) (coordinates b w (integer b w x)) i = _
  rw [ev,← eq]
  change (b.repr (a * b.repr.symm (b.repr x)) i : ℤ_[2]) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Every endomorphism of M is determined by its restriction to A. -/
theorem end_ext (w : Var A → ℤ_[2]) {f g : group b w →+ group b w}
    (he : ∀ x, f (integer b w x) = g (integer b w x)) : f = g := by
  ext x : 1
  apply Subtype.ext
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let r := PadicInt.toZModPow (p := 2) n
  let z := Finsupp.mapRange (fun c : ℤ_[2] => ((r c).val : ℤ)) (by simp) (coordinates b w x)
  let y := integer b w (b.repr.symm z)
  have hy (j : I) : r (x.1 j) = r (y.1 j) := by
    change r (x.1 j) = r ↑(b.repr (b.repr.symm z) j)
    rw [LinearEquiv.apply_symm_apply]
    change r (x.1 j) = r (((r (x.1 j)).val : ℤ) : ℤ_[2])
    simp only [map_intCast,Int.cast_natCast,map_natCast,ZMod.natCast_zmod_val]
  exact (Padic.map_congr_mod _ _ f n hy i).trans
    ((congrArg (fun z' : group b w => r (z'.1 i)) (he (b.repr.symm z))).trans
      (Padic.map_congr_mod _ _ g n hy i).symm)

/-- The ring action on M. -/
noncomputable def actionHom (w : Var A → ℤ_[2]) : A →+* AddMonoid.End (group b w) where
  toFun := action b w
  map_one' := end_ext b w (fun x => by rw [action_integer,one_mul]; rfl)
  map_mul' a c := end_ext b w (fun x => by
    change action b w (a*c) (integer b w x) = action b w a (action b w c (integer b w x))
    rw [action_integer,action_integer,action_integer,mul_assoc])
  map_zero' := end_ext b w (fun x => by rw [action_integer,zero_mul,map_zero]; rfl)
  map_add' a c := end_ext b w (fun x => by
    change action b w (a+c) (integer b w x) = action b w a (integer b w x) + action b w c (integer b w x)
    rw [action_integer,action_integer,action_integer,add_mul,map_add])

/-- Corner's endomorphism-ring realization for a ring free as an abelian group. -/
noncomputable def endEquiv (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w) :
    A ≃+* AddMonoid.End (group b w) := RingEquiv.ofBijective (actionHom b w) ⟨by
  intro a c h
  have eq := congrArg (fun k : AddMonoid.End (group b w) => k (integer b w 1)) h
  apply integer_injective b w
  change action b w a (integer b w 1) = action b w c (integer b w 1) at eq
  simpa only [action_integer,mul_one] using eq,by
  intro f
  refine ⟨restriction b w hw f 1,end_ext b w fun x => ?_⟩
  change action b w (restriction b w hw f 1) (integer b w x) = _
  rw [action_integer,← restriction_eq_mul b w hw f x,integer_restriction]⟩

open Cardinal
open scoped Cardinal

theorem exists_parameters (A : Type) (hA : Cardinal.mk A ≤ 𝔠) :
    ∃ w : Var A → ℤ_[2], AlgebraicIndependent ℤ w := by
  apply Cotorsion.exists_algebraicIndependent_padicInt
  calc Cardinal.mk (Var A) = Cardinal.mk A * 2 := by simp [Var,mk_prod]
       _ ≤ 𝔠 * 𝔠 := mul_le_mul' hA (nat_lt_continuum 2).le
       _ = 𝔠 := continuum_mul_self

/-- A ring of cardinality at most continuum with free additive group occurs as the
endomorphism ring of an abelian group. -/
theorem exists_endEquiv (A : Type) [Ring A] [Module.Free ℤ A] (hA : Cardinal.mk A ≤ 𝔠) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (A ≃+* AddMonoid.End M) := by
  obtain ⟨w,hw⟩ := exists_parameters A hA
  let b := Module.Free.chooseBasis ℤ A
  exact ⟨group b w,inferInstance,⟨endEquiv b w hw⟩⟩

end Cotorsion.CornerGroup
