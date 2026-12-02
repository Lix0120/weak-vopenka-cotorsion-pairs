import WvpCpc.GraphGroups.Rigidity
import Mathlib.Data.Finsupp.Basic

namespace Cotorsion.Padic
open MvPolynomial
universe u v z
variable {I : Type u} {T : Type v} {J : Type z} (w : T → ℤ_[2])
  (S : T → AddSubgroup (I → ℤ))

theorem finite_support (x : group w S) : (Function.support x.1).Finite := by
  obtain ⟨n,p,_,hp⟩ := x.2
  apply p.finite_support.subset
  intro i h
  contrapose! h
  have he := congrFun hp i
  simp only [Function.mem_support,not_not] at h
  simp only [Function.mem_support,not_not]
  have eq : (2 : ℤ_[2])^n * x.1 i = 0 := by
    simpa [evaluate,h,nsmul_eq_mul] using he.symm
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

/-- The integral lattice in the group. -/
noncomputable def integer : (I →₀ ℤ) →+ group w S where
  toFun a := ⟨fun i => (a i : ℤ_[2]),by
    classical
    apply le_saturation
    let p := Finsupp.mapRange (C : ℤ →+* MvPolynomial T ℤ) (map_zero _) a
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · intro i d hd
      have hn : d ≠ 0 := fun eq => by simp [eq] at hd
      change (C (a i) : MvPolynomial T ℤ).coeff d = 0
      rw [coeff_C,if_neg (Ne.symm hn)]
    · intro t
      convert (S t).zero_mem using 1
      funext i
      change (C (a i) : MvPolynomial T ℤ).coeff (Finsupp.single t 1) = 0
      rw [coeff_C,if_neg (show (0 : T →₀ ℕ) ≠ Finsupp.single t 1 by
        intro h
        apply Nat.zero_ne_one
        simpa only [Finsupp.zero_apply,Finsupp.single_eq_same] using congrArg (fun d : T →₀ ℕ => d t) h)]
    · funext i
      simp [evaluate,p]⟩
  map_zero' := Subtype.ext (funext fun _ => Int.cast_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Int.cast_add _ _)

@[simp] theorem integer_apply (a : I →₀ ℤ) (i : I) : (integer w S a).1 i = a i := rfl

/-- Each vector in Sₜ gives both an integral vector and its wₜ multiple in the group. -/
theorem smul_integer_mem (t : T) (a : I →₀ ℤ) (ha : (⇑a : I → ℤ) ∈ S t) :
    (fun i => w t * (a i : ℤ_[2])) ∈ group w S := by
  classical
  apply le_saturation
  let p := Finsupp.mapRange (fun b : ℤ => (C b : MvPolynomial T ℤ) * X t) (by simp) a
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro i d hd
    have hn : Finsupp.single t 1 ≠ d := fun e => by simp [← e] at hd
    change coeff d (C (a i) * X t) = 0
    rw [coeff_C_mul,coeff_X',if_neg hn,mul_zero]
  · intro s
    by_cases hs : t = s
    · subst s
      simpa only [p,Finsupp.mapRange_apply,coeff_C_mul,coeff_X,mul_one] using ha
    · have hn : Finsupp.single t (1 : ℕ) ≠ Finsupp.single s 1 := by simp [Finsupp.single_eq_single_iff,hs]
      simpa only [p,Finsupp.mapRange_apply,coeff_C_mul,coeff_X',if_neg hn,mul_zero] using (S s).zero_mem
  · funext i
    simp [evaluate,p,mul_comm]

/-- Integral vectors determine every additive map to a subgroup of a power of ℤ₂. -/
theorem hom_ext_integer {B : AddSubgroup (J → ℤ_[2])} (f g : group w S →+ B)
    (he : ∀ a, f (integer w S a) = g (integer w S a)) : f = g := by
  classical
  ext x : 1
  apply Subtype.ext
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let r := PadicInt.toZModPow (p := 2) n
  let a := Finsupp.ofSupportFinite (fun i => ((x.1 i).appr n : ℤ)) (by
    apply (finite_support w S x).subset
    intro i hi
    contrapose! hi
    simp only [Function.mem_support,not_not] at hi
    simp only [Function.mem_support,not_not]
    rw [hi]
    have hz : r 0 = ((0 : ℤ_[2]).appr n : ZMod (2^n)) := rfl
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (hz.symm.trans (map_zero r))
    exact_mod_cast Nat.eq_zero_of_dvd_of_lt hd (PadicInt.appr_lt _ _))
  have ha (i : I) : (a i : ℤ_[2]) = ↑((x.1 i).appr n) := by simp [a,Finsupp.ofSupportFinite]
  choose c hc using fun i => Ideal.mem_span_singleton.mp (PadicInt.appr_spec n (x.1 i))
  have eq : (2^n : ℕ) • c = x.1 - (integer w S a).1 := by
    funext i
    change (2^n : ℕ) • c i = x.1 i - (a i : ℤ_[2])
    simpa [nsmul_eq_mul,ha] using (hc i).symm
  have hc' : c ∈ group w S := mem_saturation_of_pow_smul _ n c
    (eq ▸ (group w S).sub_mem x.2 (integer w S a).2)
  have ez : (2^n : ℕ) • (⟨c,hc'⟩ : group w S) = x - integer w S a := Subtype.ext eq
  have hr (k : group w S →+ B) : r ((k x).1 j) = r ((k (integer w S a)).1 j) := by
    have e := congrArg (fun q : B => r (q.1 j)) (congrArg k ez)
    simp only [map_nsmul,map_sub,AddSubgroup.coe_sub,AddSubgroup.coe_nsmul,Pi.sub_apply,
      Pi.smul_apply,nsmul_eq_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at e
    exact sub_eq_zero.mp e.symm
  change r ((f x).1 j) = r ((g x).1 j)
  rw [hr f,hr g,he]

end Cotorsion.Padic
