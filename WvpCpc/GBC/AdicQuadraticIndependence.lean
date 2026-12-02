import WvpCpc.GBC.AdicLinearIndependence

namespace Cotorsion.GBC.InternalPadic.IndependentFamily
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {θ w : M} (W : IndependentFamily N θ w)
noncomputable section

def previousRing (i : Point (r:=r) (θ:=θ)) : Subring (Pad N) where
  carrier := {x | r x.1 (adjoin N (previous (h:=h) (w:=w) i))}
  zero_mem' := by simpa only [map_zero] using integer_mem_adjoin N (W.previous_subset i) 0
  one_mem' := by simpa only [map_one] using integer_mem_adjoin N (W.previous_subset i) 1
  add_mem' := fun hx hy => (add_mul_mem_adjoin N (W.previous_subset i) hx hy).1
  mul_mem' := fun hx hy => (add_mul_mem_adjoin N (W.previous_subset i) hx hy).2
  neg_mem' := by
    intro x hx
    simpa only [map_neg,map_one,neg_one_mul] using (add_mul_mem_adjoin N (W.previous_subset i) (integer_mem_adjoin N (W.previous_subset i) (-1)) hx).2

theorem int_mem (i : Point (r:=r) (θ:=θ)) (a : Element N) : integerHom N a ∈ W.previousRing i :=
  integer_mem_adjoin N (W.previous_subset i) a

private theorem zero_of_linear (i : Point (r:=r) (θ:=θ)) {b c : Pad N}
    (bm : b ∈ W.previousRing i) (cm : c ∈ W.previousRing i) (eq : b*W.value i+c=0) : b=0 ∧ c=0 :=
  (W.quadratic i ((W.previousRing i).zero_mem) bm cm (by simpa only [zero_mul,zero_add] using eq)).2

abbrev integerCoeff (v : IntegralVector N θ) (i : Point (r:=r) (θ:=θ)) := integerHom N (coefficientInteger N (coeff v i))

private theorem coeff_eq_zero {v : IntegralVector N θ} {i : Point (r:=r) (θ:=θ)} (eq : integerCoeff v i=0) : coeff v i=0 :=
  Subtype.ext (congrArg Subtype.val (integerHom_injective N (eq.trans (map_zero _).symm)))

private theorem support_le (j : Point (r:=r) (θ:=θ)) (v u : IntegralVector N θ) (a b : Element N)
    (eq : W.value j*(integerHom N a+evaluate N W.func v)=integerHom N b+evaluate N W.func u) :
    ∀ i, (coeff v i ≠ 0 ∨ coeff u i ≠ 0) → r i.1 j.1 ∨ i=j := by
  classical
  intro i hi
  by_contra notle
  obtain ⟨l,hl,maxi⟩ := W.exists_max_support v u ⟨i,hi⟩
  have ji : r j.1 i.1 := ((h.ordinal_trichotomy (Model.ordinal_mem W.ord i.2) (Model.ordinal_mem W.ord j.2)).resolve_left
    (fun lt => notle (Or.inl lt))).resolve_left (fun eq => notle (Or.inr (Subtype.ext eq)))
  have jl : r j.1 l.1 := (maxi i hi).elim (fun il => (Model.ordinal_mem W.ord l.2).1 i.1 il j.1 ji) (fun eq => eq ▸ ji)
  let R := W.previousRing l
  have vm : evaluate N W.func (remove v l) ∈ R := W.removed_previous _ _ (fun s hs => maxi s (Or.inl hs))
  have um : evaluate N W.func (remove u l) ∈ R := W.removed_previous _ _ (fun s hs => maxi s (Or.inr hs))
  have jm : W.value j ∈ R := W.value_mem_previous jl
  let p := W.value j*integerCoeff v l-integerCoeff u l
  let q := W.value j*(integerHom N a+evaluate N W.func (remove v l))-(integerHom N b+evaluate N W.func (remove u l))
  have pm : p ∈ R := R.sub_mem (R.mul_mem jm (W.int_mem l _)) (W.int_mem l _)
  have qm : q ∈ R := R.sub_mem (R.mul_mem jm (R.add_mem (W.int_mem l _) vm)) (R.add_mem (W.int_mem l _) um)
  have zero : p*W.value l+q=0 := by
    unfold p q
    rw [W.evaluate_split v l,W.evaluate_split u l] at eq
    linear_combination eq
  have pz := (W.zero_of_linear l pm qm zero).1
  have minus : -integerCoeff u l ∈ W.previousRing j := (W.previousRing j).neg_mem (W.int_mem j _)
  have eqn : integerCoeff v l*W.value j+ -integerCoeff u l=0 := by
    rw [_root_.mul_comm,← sub_eq_add_neg]
    exact pz
  obtain ⟨vc,uc⟩ := W.zero_of_linear j (W.int_mem j _) minus eqn
  exact hl.elim (fun ne => ne (coeff_eq_zero vc)) (fun ne => ne (coeff_eq_zero (neg_eq_zero.mp uc)))

def integralScalar (a : Element N) : (Coefficients.integer N).Element := ⟨a.1,a.2⟩

/-- A product of one parameter and an affine integral linear combination of all parameters. -/
theorem mul_evaluate_eq (j : Point (r:=r) (θ:=θ)) {v u : IntegralVector N θ} {a b : Element N}
    (eq : W.value j*(integerHom N a+evaluate N W.func v)=integerHom N b+evaluate N W.func u) :
    v=0 ∧ b=0 ∧ u=(integralScalar a) • FreeModule.basisVector (Coefficients.integer N) j := by
  let R := W.previousRing j
  have bound := W.support_le j v u a b eq
  let x := evaluate N W.func (remove v j)
  let y := evaluate N W.func (remove u j)
  have xm : x ∈ R := W.removed_previous _ _ (fun s hs => bound s (Or.inl hs))
  have ym : y ∈ R := W.removed_previous _ _ (fun s hs => bound s (Or.inr hs))
  let A := integerCoeff v j
  let B := integerHom N a+x-integerCoeff u j
  let C := -(integerHom N b+y)
  have am : A ∈ R := W.int_mem j _
  have bm : B ∈ R := R.sub_mem (R.add_mem (W.int_mem j _) xm) (W.int_mem j _)
  have cm : C ∈ R := R.neg_mem (R.add_mem (W.int_mem j _) ym)
  have zero : A*W.value j*W.value j+B*W.value j+C=0 := by
    unfold A B C x y
    rw [W.evaluate_split v j,W.evaluate_split u j] at eq
    linear_combination eq
  obtain ⟨av,bv,cv⟩ := W.quadratic j am bm cm zero
  have xe : x=integerHom N (coefficientInteger N (coeff u j)-a) := by
    rw [map_sub]; change integerHom N a+x-integerCoeff u j=0 at bv; linear_combination bv
  have ye : y=integerHom N (-b) := by
    rw [map_neg]; change -(integerHom N b+y)=0 at cv; linear_combination -cv
  obtain ⟨vx,ua⟩ := W.evaluate_eq_integer xe
  obtain ⟨uy,bz⟩ := W.evaluate_eq_integer ye
  have v0 := coeff_eq_zero av
  have uv : coeff u j=(integralScalar a) := Subtype.ext (congrArg Subtype.val (show coefficientInteger N (coeff u j)=a from sub_eq_zero.mp ua))
  exact ⟨by simpa [remove,v0] using vx,neg_eq_zero.mp bz,by simpa [uv] using sub_eq_zero.mp uy⟩

end
end Cotorsion.GBC.InternalPadic.IndependentFamily
