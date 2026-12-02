import Mathlib.NumberTheory.Padics.RingHoms

namespace Cotorsion.Padic
universe u v
variable {I : Type u} {J : Type v}

/-- The 2-saturation of an additive subgroup. -/
noncomputable def saturation (A : AddSubgroup (I → ℤ_[2])) : AddSubgroup (I → ℤ_[2]) where
  carrier := {x | ∃ n : ℕ, (2 ^ n : ℕ) • x ∈ A}
  zero_mem' := ⟨0,by simpa using A.zero_mem⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n,by simpa using A.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [smul_add,pow_add]
    apply A.add_mem
    · rw [mul_comm, mul_smul]
      exact A.nsmul_mem hn _
    · rw [mul_smul]
      exact A.nsmul_mem hm _

theorem le_saturation (A : AddSubgroup (I → ℤ_[2])) : A ≤ saturation A :=
  fun _ hx => ⟨0,by simpa using hx⟩

theorem mem_saturation_of_pow_smul (A : AddSubgroup (I → ℤ_[2])) (n : ℕ) (x : I → ℤ_[2])
    (h : (2^n : ℕ) • x ∈ saturation A) : x ∈ saturation A := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+n, by simpa only [pow_add,mul_smul] using hm⟩

/-- Additive maps on a 2-saturated subgroup preserve congruence modulo each 2ⁿ. -/
theorem map_congr_mod (A : AddSubgroup (I → ℤ_[2])) (B : AddSubgroup (J → ℤ_[2]))
    (f : saturation A →+ B) (n : ℕ) {x y : saturation A}
    (h : ∀ i, PadicInt.toZModPow n (x.1 i) = PadicInt.toZModPow n (y.1 i)) (j : J) :
    PadicInt.toZModPow n ((f x).1 j) = PadicInt.toZModPow n ((f y).1 j) := by
  have hd (i : I) : x.1 i - y.1 i ∈ Ideal.span {(2 : ℤ_[2])^n} := by
    change _ ∈ Ideal.span {((2 : ℕ) : ℤ_[2])^n}
    rw [← PadicInt.ker_toZModPow (p := 2) n, RingHom.mem_ker, map_sub, h i, sub_self]
  choose c hc using fun i => Ideal.mem_span_singleton.mp (hd i)
  have eq : (2^n : ℕ) • c = x.1 - y.1 := by
    funext i
    change (2^n : ℕ) • c i = x.1 i - y.1 i
    simpa [nsmul_eq_mul] using (hc i).symm
  have hmem : c ∈ saturation A := mem_saturation_of_pow_smul A n c (eq ▸ (saturation A).sub_mem x.2 y.2)
  have ef := congrArg f (show (2^n : ℕ) • (⟨c,hmem⟩ : saturation A) = x-y from Subtype.ext eq)
  rw [map_nsmul,map_sub] at ef
  have e := congrArg (fun q : B => PadicInt.toZModPow n (q.1 j)) ef
  change PadicInt.toZModPow n ((2^n : ℕ) • (f ⟨c,hmem⟩).1 j) =
    PadicInt.toZModPow n ((f x).1 j - (f y).1 j) at e
  simp only [nsmul_eq_mul,map_mul,map_sub,map_natCast,ZMod.natCast_self,zero_mul] at e
  exact sub_eq_zero.mp e.symm

/-- An additive map on a 2-saturated subgroup preserves an integral 2-adic linear combination
of two vectors whenever the combination is in the subgroup. -/
theorem map_padic_smul_add (A : AddSubgroup (I → ℤ_[2])) (B : AddSubgroup (J → ℤ_[2]))
    (f : saturation A →+ B) (v w : ℤ_[2]) (x y z : saturation A)
    (hz : ∀ i, z.1 i = v * x.1 i + w * y.1 i) (j : J) :
    (f z).1 j = v * (f x).1 j + w * (f y).1 j := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let r := PadicInt.toZModPow (p := 2) n
  let a := v.appr n
  let b := w.appr n
  have ha : r v = ↑a := rfl
  have hb : r w = ↑b := rfl
  have hc (i : I) : r (z.1 i) = r ((a • x + b • y : saturation A).1 i) := by
    change r (z.1 i) = r (a • x.1 i + b • y.1 i)
    rw [hz]
    simp only [nsmul_eq_mul,map_add,map_mul,map_natCast,ha,hb]
  have e := map_congr_mod A B f n hc j
  rw [map_add,map_nsmul,map_nsmul] at e
  change r ((f z).1 j) = r (a • (f x).1 j + b • (f y).1 j) at e
  change r ((f z).1 j) = r (v * (f x).1 j + w * (f y).1 j)
  simpa only [nsmul_eq_mul,map_add,map_mul,map_natCast,ha,hb] using e

/-- An additive map on a 2-saturated subgroup preserves multiplication by a
2-adic integer wherever the product is in the subgroup. -/
theorem map_padic_smul (A : AddSubgroup (I → ℤ_[2])) (B : AddSubgroup (J → ℤ_[2]))
    (f : saturation A →+ B) (w : ℤ_[2]) (x y : saturation A)
    (hy : ∀ i, y.1 i = w * x.1 i) (j : J) : (f y).1 j = w * (f x).1 j := by
  simpa using map_padic_smul_add A B f w 0 x x y (fun i => by simp [hy]) j

end Cotorsion.Padic
