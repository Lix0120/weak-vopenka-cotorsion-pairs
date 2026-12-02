import WvpCpc.GBC.AdicCornerGroup
import WvpCpc.GBC.AdicIntegralMap

namespace Cotorsion.GBC.InternalPadic.CornerData
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {I θ w : M} (D : CornerData N I θ w)
noncomputable section

def moduleFields := SubgroupFields N I D.group
theorem module : RightModule h (InternalInteger.fields N) D.moduleFields := D.group_closed.module (InternalInteger.axioms N) (vectorModule N I)

abbrev End (f : M) := Hom N I D.group I D.group f
variable {f g : M}

theorem map_integral (F : D.End f) (x : V (N:=N) (I:=I)) :
    ∃ y : V (N:=N) (I:=I), integral N y=applyHom N D.group_closed F (D.integral_mem x) := by
  let X := integral N x
  let z := D.family.value (D.tag 0 0)
  have eq : D.marker 0 x=scale N z X := by simp [marker,IndependentFamily.marker,integral_zero,X,z]
  have zero_scale (v : Vector N I) : scale N 0 v=0 := vector_ext N (fun i => by simp)
  have image := hom_scale_add N D.span_closed D.group_closed F z 0 (D.integral_mem x) (D.integral_mem x) (D.marker_mem 0 x)
    (by simpa only [zero_scale,add_zero] using eq)
  rw [zero_scale,add_zero] at image
  apply D.recover_integral _ (h.value_mem F.func (D.integral_mem x))
  exact (congrArg Subtype.val image) ▸ (h.value_mem F.func (D.marker_mem 0 x))

def restriction (F : D.End f) (x : V (N:=N) (I:=I)) := (D.map_integral F x).choose

theorem restriction_spec (F : D.End f) (x : V (N:=N) (I:=I)) : integral N (D.restriction F x) = applyHom N D.group_closed F (D.integral_mem x) :=
  (D.map_integral F x).choose_spec

theorem restriction_mul (F : D.End f) (x a : V (N:=N) (I:=I)) : D.restriction F (D.B.op x a)=D.B.op (D.restriction F x) a := by
  have er := hom_scale_add N D.span_closed D.group_closed F (D.family.value (D.tag 0 a)) (D.family.value (D.tag 1 a))
    (D.integral_mem x) (D.integral_mem (D.B.op x a)) (D.marker_mem a x) rfl
  rw [← D.restriction_spec F x,← D.restriction_spec F (D.B.op x a)] at er
  apply D.recover_pair
  exact (congrArg Subtype.val er) ▸ (h.value_mem F.func (D.marker_mem a x))

theorem restriction_eq_left (F : D.End f) (one : V (N:=N) (I:=I)) (left_id : ∀ x, D.B.op one x=x) (x : V (N:=N) (I:=I)) :
    D.restriction F x=D.B.op (D.restriction F one) x := by simpa only [left_id] using D.restriction_mul F one x

theorem end_zero {e : M} (F : D.End e) : h.value e (0 : Vector N I).1=(0 : Vector N I).1 :=
  Linear.map_zero h (R:=InternalInteger.fields N) (X:=D.moduleFields) (Y:=D.moduleFields) F D.module D.module

theorem end_ext (F : D.End f) (G : D.End g) (eq : ∀ x : V (N:=N) (I:=I), h.value f (integral N x).1=h.value g (integral N x).1) : f=g := by
  let S := equalizerCarrier h D.group f g
  have m (x : M) : r x S ↔ r x D.group ∧ h.value f x=h.value g x := mem_equalizer h
  have cls : Closed N (I:=I) S := by
    refine ⟨fun x hx => D.group_closed.subset _ ((m x).1 hx).1,(m _).2 ⟨D.group_closed.zero_mem,(D.end_zero F).trans (D.end_zero G).symm⟩,?_,?_⟩
    · intro x hx y hy
      obtain ⟨xm,ex⟩ := (m x).1 hx
      obtain ⟨ym,ey⟩ := (m y).1 hy
      let X : Vector N I := ⟨x,D.group_closed.subset _ xm⟩
      let Y : Vector N I := ⟨y,D.group_closed.subset _ ym⟩
      have e₁ : applyHom N D.group_closed F (v:=X) xm=applyHom N D.group_closed G (v:=X) xm := Subtype.ext ex
      have e₂ : applyHom N D.group_closed F (v:=Y) ym=applyHom N D.group_closed G (v:=Y) ym := Subtype.ext ey
      refine (m _).2 ⟨D.group_closed.add N (x:=X) (y:=Y) xm ym,?_⟩
      exact congrArg Subtype.val ((hom_add N D.group_closed D.group_closed F (x:=X) (y:=Y) xm ym).trans
        ((congrArg₂ (·+·) e₁ e₂).trans (hom_add N D.group_closed D.group_closed G (x:=X) (y:=Y) xm ym).symm))
    · intro a ha x hx
      obtain ⟨xm,ex⟩ := (m x).1 hx
      let X : Vector N I := ⟨x,D.group_closed.subset _ xm⟩
      let A : Element N := ⟨a,ha⟩
      have e : applyHom N D.group_closed F (v:=X) xm=applyHom N D.group_closed G (v:=X) xm := Subtype.ext ex
      rw [vectorFields_smul N A X]
      refine (m _).2 ⟨D.group_closed.scale_int N (x:=X) A xm,?_⟩
      exact congrArg Subtype.val ((hom_scale N D.group_closed D.group_closed F A (x:=X) xm).trans
        ((congrArg (scale N (integerHom N A)) e).trans (hom_scale N D.group_closed D.group_closed G A (x:=X) xm).symm))
  have gen : SubsetOf r D.generators S := by
    intro z hz
    rcases D.mem_generators.1 hz with ⟨x,rfl⟩|⟨a,x,rfl⟩
    · exact (m _).2 ⟨D.integral_mem x,eq x⟩
    · let ℓ := D.family.value (D.tag 0 a)
      let t := D.family.value (D.tag 1 a)
      have fz := hom_scale_add N D.span_closed D.group_closed F ℓ t (D.integral_mem x) (D.integral_mem (D.B.op x a)) (D.marker_mem a x) rfl
      have gz := hom_scale_add N D.span_closed D.group_closed G ℓ t (D.integral_mem x) (D.integral_mem (D.B.op x a)) (D.marker_mem a x) rfl
      have e (v : V (N:=N) (I:=I)) : applyHom N D.group_closed F (D.integral_mem v)=applyHom N D.group_closed G (D.integral_mem v) := Subtype.ext (eq v)
      rw [e x,e (D.B.op x a),← gz] at fz
      exact (m _).2 ⟨D.marker_mem a x,congrArg Subtype.val fz⟩
  apply h.function_ext F.func G.func
  intro x xm
  let X : Vector N I := ⟨x,D.group_closed.subset _ xm⟩
  obtain ⟨n,nm⟩ := (mem_saturation N X).1 xm
  let p := integerHom N (power N n)
  have pn : p≠0 := fun e => power_ne_zero N n (integerHom_injective N (e.trans (map_zero _).symm))
  have sz := (m _).1 (span_le cls gen _ nm)
  have same : applyHom N D.group_closed F (v:=(scale N p X)) sz.1=applyHom N D.group_closed G (v:=(scale N p X)) sz.1 := Subtype.ext sz.2
  have whole : applyHom N D.group_closed F (v:=X) xm=applyHom N D.group_closed G (v:=X) xm := by
    apply vector_ext N; intro i
    have fe := hom_scale N D.group_closed D.group_closed F (power N n) (x:=X) xm
    have ge := hom_scale N D.group_closed D.group_closed G (power N n) (x:=X) xm
    have e := congrArg (coordinate N · i) (fe.symm.trans (same.trans ge))
    simp only [coord_scale] at e
    exact mul_left_cancel₀ pn e
  exact congrArg Subtype.val whole

end
end Cotorsion.GBC.InternalPadic.CornerData
