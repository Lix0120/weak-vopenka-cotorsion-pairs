import WvpCpc.GBC.AdicSaturation

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

namespace Closed
variable {I S : M} (C : Closed N (I:=I) S)
include C

theorem add {x y : Vector N I} (hx : r x.1 S) (hy : r y.1 S) : r (x+y).1 S := C.add_mem _ hx _ hy

theorem scale_int (a : Element N) {x : Vector N I} (hx : r x.1 S) : r (scale N (integerHom N a) x).1 S :=
  (vectorFields_smul N a x) ▸ C.smul_mem _ a.2 _ hx

theorem neg {x : Vector N I} (hx : r x.1 S) : r (-x).1 S := by
  have e : scale N (integerHom N (-1)) x = -x := by apply vector_ext N; intro i; simp
  exact e ▸ C.scale_int N (-1) hx

theorem sub {x y : Vector N I} (hx : r x.1 S) (hy : r y.1 S) : r (x-y).1 S := by
  rw [sub_eq_add_neg]
  exact C.add N hx (C.neg N hy)

end Closed

abbrev SubgroupFields (I S : M) := submodule h (InternalInteger.fields N) (vectorFields N I) S
abbrev Hom (I S J T f : M) := Linear h (carrier N) (SubgroupFields N I S) (SubgroupFields N J T) f

variable {I S J T f : M}

def applyHom (D : Closed N (I:=J) T) (F : Hom N I S J T f) {v : Vector N I} (hv : r v.1 S) : Vector N J :=
  ⟨h.value f v.1,D.subset _ (h.value_mem F.func hv)⟩

theorem hom_add (C : Closed N (I:=I) S) (D : Closed N (I:=J) T) (F : Hom N I S J T f)
    {x y : Vector N I} (hx : r x.1 S) (hy : r y.1 S) :
    applyHom N D F (C.add N hx hy)=applyHom N D F hx+applyHom N D F hy := by
  have e := F.map_add _ hx _ hy
  change h.value f (h.bin (h.restrictBin _ S S) _ _)=h.bin (h.restrictBin _ T T) _ _ at e
  rw [h.restrictBin_value _ hx hy,h.restrictBin_value _ (show r (h.value f x.1) T from h.value_mem F.func hx) (show r (h.value f y.1) T from h.value_mem F.func hy)] at e
  exact Subtype.ext e

theorem hom_scale (C : Closed N (I:=I) S) (D : Closed N (I:=J) T) (F : Hom N I S J T f)
    (a : Element N) {x : Vector N I} (hx : r x.1 S) :
    applyHom N D F (C.scale_int N a hx)=scale N (integerHom N a) (applyHom N D F hx) := by
  have e := F.map_smul _ a.2 _ hx
  change h.value f (h.bin (h.restrictBin _ _ S) _ _)=h.bin (h.restrictBin _ _ T) _ _ at e
  rw [h.restrictBin_value _ a.2 hx,h.restrictBin_value _ a.2 (show r (h.value f x.1) T from h.value_mem F.func hx),vectorFields_smul N a x] at e
  exact Subtype.ext (e.trans (vectorFields_smul N a (applyHom N D F hx)))

/-- An internal integer-linear map out of a 2-saturated submodule preserves every
two-term 2-adic linear combination which is in its domain. -/
theorem hom_scale_add (C : Closed N (I:=I) S) (D : Closed N (I:=J) T)
    (F : Hom N I (saturation N I S) J T f) (a b : Pad N) {x y z : Vector N I}
    (hx : r x.1 (saturation N I S)) (hy : r y.1 (saturation N I S)) (hz : r z.1 (saturation N I S))
    (eq : z=scale N a x+scale N b y) :
    applyHom N D F hz = scale N a (applyHom N D F hx) + scale N b (applyHom N D F hy) := by
  let A := saturation_closed N C
  apply sub_eq_zero.1
  apply vector_separated N
  intro n
  let p := integerHom N (power N n)
  obtain ⟨u,a₁,ea⟩ := approximation N a n
  obtain ⟨v,bt,eb⟩ := approximation N b n
  have e₁ : a=p*a₁+integerHom N u := sub_eq_iff_eq_add.1 ea
  have e₂ : b=p*bt+integerHom N v := sub_eq_iff_eq_add.1 eb
  let d := scale N a₁ x + scale N bt y
  let k := scale N (integerHom N u) x+scale N (integerHom N v) y
  have memK : r k.1 (saturation N I S) := A.add N (A.scale_int N u hx) (A.scale_int N v hy)
  have pd : scale N p d = z-k := by
    apply vector_ext N; intro i
    rw [eq,e₁,e₂]
    simp only [d,k,coord_sub,coord_add,coord_scale]
    ring
  have hd : r d.1 (saturation N I S) := saturation_pure N n d (pd.symm ▸ A.sub N hz memK)
  have de : z=scale N p d+k := (sub_eq_iff_eq_add.1 pd.symm)
  have image := hom_add N A D F (A.scale_int N (power N n) hd) memK
  have same : applyHom N D F hz=applyHom N D F (A.add N (A.scale_int N (power N n) hd) memK) :=
    Subtype.ext (congrArg (h.value f) (congrArg Subtype.val de))
  have fk : applyHom N D F (v:=k) memK=scale N (integerHom N u) (applyHom N D F hx)+scale N (integerHom N v) (applyHom N D F hy) :=
    (hom_add N A D F (A.scale_int N u hx) (A.scale_int N v hy)).trans
      (congrArg₂ (· + ·) (hom_scale N A D F u hx) (hom_scale N A D F v hy))
  have whole := (same.trans image).trans (congrArg₂ (· + ·) (hom_scale N A D F (power N n) hd) fk)
  refine ⟨applyHom N D F hd - (scale N a₁ (applyHom N D F hx) + scale N bt (applyHom N D F hy)),?_⟩
  apply vector_ext N; intro i
  rw [whole,e₁,e₂]
  simp only [coord_sub,coord_add,coord_scale,p]
  ring

theorem integer_power_dvd_iff (n : N.Element) (a : Element N) :
    integerHom N (power N n) ∣ integerHom N a ↔ power N n ∣ a := by
  constructor
  · rintro ⟨x,e⟩
    have d := (quotient_linear_iff N (const N a) n 0).1 ⟨x,by rw [map_zero,zero_add]; exact e⟩
    simpa using d
  · rintro ⟨b,rfl⟩
    exact ⟨_,map_mul _ _ _⟩

/-- The internal integers are 2-pure in their 2-adic completion. -/
theorem integer_pure (n : N.Element) (a : Element N) (x : Pad N)
    (e : integerHom N (power N n)*x=integerHom N a) : ∃ b : Element N, x=integerHom N b := by
  obtain ⟨b,eq⟩ := (integer_power_dvd_iff N n a).1 ⟨x,e.symm⟩
  have nz : integerHom N (power N n)≠0 := fun zero => power_ne_zero N n (integerHom_injective N (zero.trans (map_zero _).symm))
  exact ⟨b,mul_left_cancel₀ nz (e.trans ((congrArg (integerHom N) eq).trans (map_mul _ _ _)))⟩


end
end Cotorsion.GBC.InternalPadic
