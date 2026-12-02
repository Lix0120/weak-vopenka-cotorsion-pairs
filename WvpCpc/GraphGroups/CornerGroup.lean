import WvpCpc.GraphGroups.IntegralVectors
import WvpCpc.GraphGroups.Padic
import Mathlib.LinearAlgebra.Basis.Basic

namespace Cotorsion.CornerGroup
open MvPolynomial Classical
universe u v
variable {A : Type u} [Ring A] {I : Type v} (b : Basis I ℤ A)

abbrev Var (A : Type u) := A × Bool

/-- The A-valued coefficient of a monomial. -/
noncomputable def coeffA (d : Var A →₀ ℕ) : (I →₀ MvPolynomial (Var A) ℤ) →+ A :=
  b.repr.symm.toLinearMap.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom
    { toFun := coeff d, map_zero' := coeff_zero d, map_add' := fun _ _ => coeff_add d _ _ })

/-- Polynomial vectors with the coefficient relation for each a ∈ A. -/
noncomputable def polynomials : AddSubgroup (I →₀ MvPolynomial (Var A) ℤ) where
  carrier := {p | p ∈ Padic.polynomials (fun _ : Var A => (⊤ : AddSubgroup (I → ℤ))) ∧
    ∀ a : A, coeffA b (Finsupp.single (a,true) 1) p = coeffA b (Finsupp.single (a,false) 1) p * a}
  zero_mem' := ⟨(Padic.polynomials _).zero_mem,by simp⟩
  add_mem' := by
    rintro p q ⟨hp,h⟩ ⟨hq,h'⟩
    exact ⟨(Padic.polynomials _).add_mem hp hq, fun a => by rw [map_add,map_add,h a,h' a,add_mul]⟩
  neg_mem' := by
    rintro p ⟨hp,h⟩
    exact ⟨(Padic.polynomials _).neg_mem hp, fun a => by rw [map_neg,map_neg,h a,neg_mul]⟩

/-- Corner's subgroup for the variables zₐ and wₐ. -/
noncomputable def group (w : Var A → ℤ_[2]) :=
  Padic.saturation ((polynomials b).map (Padic.evaluate w))

theorem group_le (w : Var A → ℤ_[2]) :
    group b w ≤ Padic.group w (fun _ : Var A => (⊤ : AddSubgroup (I → ℤ))) := by
  rintro x ⟨n,p,hp,e⟩
  exact ⟨n,p,hp.1,e⟩

/-- The coordinates of an integral element. -/
noncomputable def constVector (a : A) : I →₀ MvPolynomial (Var A) ℤ :=
  Finsupp.mapRange C (map_zero _) (b.repr a)

@[simp] theorem constVector_apply (a : A) (i : I) : constVector b a i = C (b.repr a i) := rfl

theorem coeffA_const (a : A) (d : Var A →₀ ℕ) (hd : d ≠ 0) : coeffA b d (constVector b a) = 0 := by
  apply b.repr.injective
  change b.repr (b.repr.symm _) = _
  rw [LinearEquiv.apply_symm_apply,map_zero]
  ext i
  change coeff d (C (b.repr a i)) = 0
  classical
  rw [coeff_C,if_neg (Ne.symm hd)]

private theorem single_one_ne_zero {T : Type*} (t : T) : Finsupp.single t (1 : ℕ) ≠ 0 :=
  fun h => Nat.one_ne_zero (by simpa only [Finsupp.single_eq_same,Finsupp.zero_apply] using congrArg (fun d : T →₀ ℕ => d t) h)

theorem const_mem (a : A) : constVector b a ∈ polynomials b := by
  classical
  refine ⟨⟨?_,fun _ => trivial⟩,?_⟩
  · intro i d hd
    have hn : d ≠ 0 := fun e => by simp [e] at hd
    rw [constVector_apply,coeff_C,if_neg (Ne.symm hn)]
  · intro r
    rw [coeffA_const b a _ (single_one_ne_zero _), coeffA_const b a _ (single_one_ne_zero _),zero_mul]

/-- A embeds into Corner's group. -/
noncomputable def integer (w : Var A → ℤ_[2]) : A →+ group b w where
  toFun a := ⟨fun i => (b.repr a i : ℤ_[2]),Padic.le_saturation _
    ⟨constVector b a,const_mem b a,funext fun i => aeval_const i⟩⟩
  map_zero' := Subtype.ext <| funext fun i => by simp
  map_add' _ _ := Subtype.ext <| funext fun i => by simp
where
  aeval_const {a : A} (i : I) : Padic.evaluate w (constVector b a) i = (b.repr a i : ℤ_[2]) := by
    simp [Padic.evaluate]

/-- The polynomial zₐx + wₐy. -/
noncomputable def pair (a x y : A) : I →₀ MvPolynomial (Var A) ℤ :=
  Finsupp.mapRange (fun n : ℤ => C n * X (a,false)) (by simp) (b.repr x) +
  Finsupp.mapRange (fun n : ℤ => C n * X (a,true)) (by simp) (b.repr y)

@[simp] theorem pair_apply (a x y : A) (i : I) :
    pair b a x y i = C (b.repr x i) * X (a,false) + C (b.repr y i) * X (a,true) := rfl

private theorem coeff_single_pair (a x y : A) (t : Var A) :
    coeffA b (Finsupp.single t 1) (pair b a x y) =
      (if t = (a,false) then x else 0) + (if t = (a,true) then y else 0) := by
  classical
  apply b.repr.injective
  change b.repr (b.repr.symm _) = _
  rw [LinearEquiv.apply_symm_apply,map_add]
  ext i
  change coeff _ (pair b a x y i) = _
  rw [pair_apply,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X',coeff_X']
  obtain ⟨d,k⟩ := t
  cases k <;> by_cases h : d = a <;> simp_all [Finsupp.single_eq_single_iff,eq_comm]

theorem marker_mem (a x : A) : pair b a x (x*a) ∈ polynomials b := by
  classical
  refine ⟨⟨?_,fun _ => trivial⟩,?_⟩
  · intro i d hd
    have hn (t : Var A) : Finsupp.single t 1 ≠ d := fun e => by simp [← e] at hd
    rw [pair_apply,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X',coeff_X',if_neg (hn _),if_neg (hn _)]
    simp
  · intro r
    rw [coeff_single_pair,coeff_single_pair]
    by_cases h : r = a <;> simp [h]

theorem marker_padic_mem (w : Var A → ℤ_[2]) (a x : A) :
    (fun i => w (a,false) * ↑(b.repr x i) + w (a,true) * ↑(b.repr (x*a) i)) ∈ group b w := by
  apply Padic.le_saturation
  exact ⟨pair b a x (x*a),marker_mem b a x,funext fun i => by simp [Padic.evaluate,mul_comm]⟩

/-- The relations zₐx + wₐy ∈ M on integral pairs recover y = xa. -/
theorem eq_mul_of_pair_mem (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w) (a x y : A)
    (h : (fun i => w (a,false) * ↑(b.repr x i) + w (a,true) * ↑(b.repr y i)) ∈ group b w) :
    y = x * a := by
  obtain ⟨n,q,hq,eq⟩ := h
  have eqp : q = (2^n : ℕ) • pair b a x y := by
    ext i : 1
    apply hw
    change aeval w (q i) = aeval w ((2^n : ℕ) • pair b a x y i)
    have e := congrFun eq i
    change aeval w (q i) = (2^n : ℕ) • _ at e
    rw [e,map_nsmul]
    congr 1
    simp [mul_comm]
  have e := hq.2 a
  rw [eqp,map_nsmul,map_nsmul,coeff_single_pair,coeff_single_pair] at e
  simp only [Prod.mk.injEq,true_and,Bool.true_eq_false,Bool.false_eq_true,if_true,if_false,
    zero_add,add_zero,eq_self] at e
  have e' : (2^n : ℕ) • y = (2^n : ℕ) • (x*a) := by
    simpa only [nsmul_eq_mul,mul_assoc] using e
  apply b.repr.injective
  ext i
  have eb := congrArg b.repr e'
  rw [map_nsmul,map_nsmul] at eb
  have ei := DFunLike.congr_fun eb i
  change (2^n : ℕ) • b.repr y i = (2^n : ℕ) • b.repr (x*a) i at ei
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at ei
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) ei

theorem integer_injective (w : Var A → ℤ_[2]) : Function.Injective (integer b w) := by
  intro a c h
  apply b.repr.injective
  ext i
  apply Int.cast_injective (α := ℤ_[2])
  exact congrArg (fun x : group b w => x.1 i) h

/-- If z₀x is in M, the element x is in A. -/
theorem exists_integer (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w) (x : group b w)
    (hx : (fun i => w (0,false) * x.1 i) ∈ group b w) :
    ∃ a : A, integer b w a = x := by
  let S := fun _ : Var A => (⊤ : AddSubgroup (I → ℤ))
  let x' : Padic.group w S := ⟨x.1,group_le b w x.2⟩
  obtain ⟨v,_,hv⟩ := Padic.exists_int_mem w hw S (0,false) (fun _ _ _ => trivial)
    x' (group_le b w hx)
  have hs : (Function.support v).Finite := by
    apply (Padic.finite_support w S x').subset
    intro i hi
    change (x'.1 i) ≠ 0
    rw [← hv]
    exact_mod_cast hi
  let c := Finsupp.ofSupportFinite v hs
  refine ⟨b.repr.symm c,Subtype.ext (funext fun i => ?_)⟩
  change ((b.repr (b.repr.symm c) i : ℤ) : ℤ_[2]) = x.1 i
  rw [LinearEquiv.apply_symm_apply]
  exact hv i

/-- Every endomorphism of M maps A to A. -/
theorem exists_integer_map (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w)
    (f : group b w →+ group b w) (a : A) : ∃ c : A, integer b w c = f (integer b w a) := by
  have hm : (fun i => w (0,false) * (integer b w a).1 i) ∈ group b w := by
    simpa [integer] using marker_padic_mem b w 0 a
  let x : group b w := ⟨_,hm⟩
  have hq : (f x).1 = fun i => w (0,false) * (f (integer b w a)).1 i :=
    funext (Padic.map_padic_smul _ _ f _ _ x (fun _ => rfl))
  exact exists_integer b w hw _ (hq ▸ (f x).2)

/-- Restriction of an endomorphism to A. -/
noncomputable def restriction (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w)
    (f : group b w →+ group b w) : A →+ A where
  toFun a := (exists_integer_map b w hw f a).choose
  map_zero' := by
    apply integer_injective b w
    exact (exists_integer_map b w hw f 0).choose_spec.trans (by simp)
  map_add' a c := by
    apply integer_injective b w
    rw [map_add,(exists_integer_map b w hw f a).choose_spec,(exists_integer_map b w hw f c).choose_spec,
      (exists_integer_map b w hw f (a+c)).choose_spec,map_add,map_add]

theorem integer_restriction (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w)
    (f : group b w →+ group b w) (a : A) :
    integer b w (restriction b w hw f a) = f (integer b w a) :=
  (exists_integer_map b w hw f a).choose_spec

/-- On A every group endomorphism is multiplication on the left by its value on 1. -/
theorem restriction_eq_mul (w : Var A → ℤ_[2]) (hw : AlgebraicIndependent ℤ w)
    (f : group b w →+ group b w) (a : A) : restriction b w hw f a = restriction b w hw f 1 * a := by
  let e := integer b w
  let z : group b w := ⟨_,marker_padic_mem b w a 1⟩
  have hz (i) : z.1 i = w (a,false) * (e 1).1 i + w (a,true) * (e a).1 i := by
    change _ = w (a,false) * (b.repr 1 i : ℤ_[2]) + w (a,true) * (b.repr a i : ℤ_[2])
    simp [z]
  have eq := funext (Padic.map_padic_smul_add _ _ f _ _ (e 1) (e a) z hz)
  have eval (c : A) (i : I) : (f (e c)).1 i = (b.repr (restriction b w hw f c) i : ℤ_[2]) :=
    congrArg (fun q : group b w => q.1 i) (integer_restriction b w hw f c).symm
  have ep : (f z).1 = fun i => w (a,false) * ↑(b.repr (restriction b w hw f 1) i) +
      w (a,true) * ↑(b.repr (restriction b w hw f a) i) := eq.trans (funext fun i => by
    exact congrArg₂ (fun r s : ℤ_[2] => w (a,false) * r + w (a,true) * s) (eval 1 i) (eval a i))
  exact eq_mul_of_pair_mem b w hw a _ _ (ep ▸ (f z).2)

end Cotorsion.CornerGroup
