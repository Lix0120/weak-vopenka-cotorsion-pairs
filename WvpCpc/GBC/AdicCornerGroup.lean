import WvpCpc.GBC.AdicMarkerRelations
import WvpCpc.GBC.SubmoduleSpan
import WvpCpc.GBC.BilinearExtension
import WvpCpc.GBC.RealCodeWords

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
noncomputable section

structure CornerData (N : NaturalNumbers h) (I θ w : M) where
  family : IndependentFamily N θ w
  B : FreeModule.Bilinear (Coefficients.integer N) I I I
  tags : M
  tag_inj : Injection h (h.product N.set (FreeModule.coefficients (Coefficients.integer N) I)) θ tags

namespace CornerData
variable {I θ w : M} (D : CornerData N I θ w)

abbrev base := FreeModule.coefficients (Coefficients.integer N) I
abbrev V := IntegralVector N I

def tag (k : N.Element) (a : V (N:=N) (I:=I)) : IndependentFamily.Point (r:=r) (θ:=θ) :=
  ⟨h.value D.tags (h.opair k.1 a.1),h.value_mem D.tag_inj.func (h.pair_mem_product.2 ⟨k.2,a.2⟩)⟩

theorem tag_eq {k t : N.Element} {a b : V (N:=N) (I:=I)} : D.tag k a=D.tag t b ↔ k=t ∧ a=b := by
  constructor
  · intro eq
    obtain ⟨e₁,e₂⟩ := h.opair_inj (D.tag_inj.inj _ (h.pair_mem_product.2 ⟨k.2,a.2⟩) _ (h.pair_mem_product.2 ⟨t.2,b.2⟩) (congrArg Subtype.val eq))
    exact ⟨Subtype.ext e₁,Subtype.ext e₂⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem tag_ne (a : V (N:=N) (I:=I)) : D.tag 0 a≠D.tag 1 a := fun e => h.successor_ne_empty _ (congrArg Subtype.val (D.tag_eq.1 e).1.symm)

def marker (a x : V (N:=N) (I:=I)) := D.family.marker (D.tag 0 a) (D.tag 1 a) x (D.B.op x a)

private def markerCode (p : M) :=
  let a := h.first p
  let x := h.second p
  let t (k : M) := h.value w (h.value D.tags (h.opair k a))
  let m (k y : M) := h.bin (FreeModule.smul (coefficients N) I) (t k) (integralCode N y)
  h.bin (FreeModule.add (coefficients N) I) (m h.emptySet x) (m (h.successor h.emptySet) (h.bin D.B.table x a))

private theorem markerCode_class : h.ClassMap D.markerCode := by
  let ct (k : M) := (h.classMap_const w).apply h ((h.classMap_const D.tags).apply h ((h.classMap_const k).pair h h.classMap_first))
  let cm (k : M) {y : M → M} (cy : h.ClassMap y) := ((h.classMap_const (FreeModule.smul (coefficients N) I)).apply h (ct k)).apply h (cy.comp h (integralCode_class N))
  exact ((h.classMap_const (FreeModule.add (coefficients N) I)).apply h (cm h.emptySet h.classMap_second)).apply h
    (cm (h.successor h.emptySet) (((h.classMap_const D.B.table).apply h h.classMap_second).apply h h.classMap_first))

private theorem markerCode_pair (a x : V (N:=N) (I:=I)) : D.markerCode (h.opair a.1 x.1)=(D.marker a x).1 := by
  simp only [markerCode,h.first_pair,h.second_pair,D.B.value x a]
  rfl

def generators := h.unionPair (h.classImage (integralCode_class N) (base (N:=N) (I:=I)))
  (h.classImage D.markerCode_class (h.product (base (N:=N) (I:=I)) (base (N:=N) (I:=I))))

theorem mem_generators {z : M} : r z D.generators ↔ (∃ x : V (N:=N) (I:=I), z=(integral N x).1) ∨
    ∃ a x : V (N:=N) (I:=I), z=(D.marker a x).1 := by
  rw [generators,h.mem_unionPair,h.mem_classImage,h.mem_classImage]
  apply or_congr
  · constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨⟨x,hx⟩,e.symm⟩
    · rintro ⟨x,e⟩
      exact ⟨x.1,x.2,e.symm⟩
  · constructor
    · rintro ⟨p,hp,eq⟩
      obtain ⟨a,ha,x,hx,ep⟩ := h.mem_product.1 hp
      let A : V (N:=N) (I:=I) := ⟨a,ha⟩
      let X : V (N:=N) (I:=I) := ⟨x,hx⟩
      exact ⟨A,X,eq.symm.trans ((congrArg D.markerCode ep).trans (D.markerCode_pair A X))⟩
    · rintro ⟨a,x,eq⟩
      exact ⟨h.opair a.1 x.1,h.pair_mem_product.2 ⟨a.2,x.2⟩,(D.markerCode_pair a x).trans eq.symm⟩

def span := InternalModule.span (h:=h) (InternalInteger.fields N) (vectorFields N I) D.generators

theorem span_closed : Closed N (I:=I) D.span := InternalModule.span_closed (vectorModule N I) _

def group := saturation N I D.span

theorem group_closed : Closed N (I:=I) D.group := saturation_closed N D.span_closed

theorem generators_le_span : SubsetOf r D.generators D.span :=
  subset_span (fun _ hz => (D.mem_generators.1 hz).elim (fun ⟨x,e⟩=>e ▸ (integral N x).2) (fun ⟨a,x,e⟩=>e ▸ (D.marker a x).2))

theorem integral_mem (x : V (N:=N) (I:=I)) : r (integral N x).1 D.group :=
  subset_saturation N D.span_closed _ (D.generators_le_span _ (D.mem_generators.2 (Or.inl ⟨x,rfl⟩)))

theorem marker_mem (a x : V (N:=N) (I:=I)) : r (D.marker a x).1 D.group :=
  subset_saturation N D.span_closed _ (D.generators_le_span _ (D.mem_generators.2 (Or.inr ⟨a,x,rfl⟩)))

theorem relations (a : V (N:=N) (I:=I)) (x : Vector N I) (hx : r x.1 D.group) :
    ∃ n : N.Element, D.family.CoefficientRelation (D.tag 0 a) (D.tag 1 a) (D.B.op.flip a) (scale N (integerHom N (power N n)) x) := by
  let j := D.tag 0 a
  let k := D.tag 1 a
  let cL := D.B.left a
  have m := D.family.mem_relationCarrier j k cL
  have cl := D.family.relationCarrier_closed j k cL
  obtain ⟨n,mem⟩ := (mem_saturation N x).1 hx
  refine ⟨n,(m _).1 (span_le cl ?_ _ mem)⟩
  intro z hz
  rcases D.mem_generators.1 hz with ⟨t,rfl⟩|⟨b,t,rfl⟩
  · exact (m _).2 (D.family.relation_integral _ _ _ _)
  · by_cases eq : b=a
    · subst b
      exact (m _).2 (D.family.relation_marker _ _ (D.tag_ne a) _ t)
    · have diff (i k : N.Element) : D.tag i b ≠ D.tag k a := fun e => eq (D.tag_eq.1 e).2
      exact (m _).2 (D.family.relation_other_marker (diff 0 0) (diff 0 1) (diff 1 0) (diff 1 1) _ _ _)

theorem recover_pair (a x y : V (N:=N) (I:=I)) (mem : r (D.family.marker (D.tag 0 a) (D.tag 1 a) x y).1 D.group) :
    y=D.B.op x a := by
  obtain ⟨n,rel⟩ := D.relations a _ mem
  exact D.family.eq_of_relation_marker _ _ (D.tag_ne a) (L:=D.B.op.flip a) (x:=x) (y:=y) n rel

theorem recover_integral (x : Vector N I) (hx : r x.1 D.group) (hy : r (scale N (D.family.value (D.tag 0 0)) x).1 D.group) :
    ∃ v : V (N:=N) (I:=I), integral N v=x := by
  apply (integral_iff N x).2
  obtain ⟨m,_,hm⟩ := D.relations 0 x hx
  obtain ⟨n,_,hn⟩ := D.relations 0 _ hy
  intro i
  obtain ⟨a,v,ex,_,_⟩ := hm i
  obtain ⟨b,u,ey,_,_⟩ := hn i
  rw [coord_scale] at ex
  rw [coord_scale,coord_scale] at ey
  exact D.family.integral_of_mul_mem _ _ ex ey

theorem exists_data {I : M} (B : FreeModule.Bilinear (Coefficients.integer N) I I I)
    (small : ∃ f, Injection h (base (N:=N) (I:=I)) (h.powerSet N.set) f) :
    ∃ θ w, ∃ D : CornerData N I θ w, D.B=B := by
  obtain ⟨θ,g,w,ot,ig,iw,avoids⟩ := quadratic_family_of_continuum N
  obtain ⟨f,hf⟩ := small
  have realA := N.realCode_power_nat.pull N ((h.classMap_const f).apply h h.classMap_id) (fun _ hx => h.value_mem hf.func hx) hf.inj
  have realN := N.realCode_power_nat.sub N (fun x hx => (h.mem_powerSet _ _).2 (N.ordinal.1 _ hx))
  obtain ⟨d,id⟩ := (realN.product N realA).injection N
  exact ⟨θ,w,⟨⟨ot,iw.func,avoids⟩,B,h.compose d g,id.then_inj ig⟩,rfl⟩

end CornerData
end
end Cotorsion.GBC.InternalPadic
