import WvpCpc.GBC.TwoElementAdditive

namespace Cotorsion.GBC.InternalModule.PointedRightAction
open FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (W : NaturalNumbers h)
variable {S : MaterialMonoidWithZero h} {P : PointedRightAction S}
noncomputable section

namespace Extension
variable (E : P.Extension (TwoElementRing.coefficients W)) (A : ContractedMonoidRing.Algebra (TwoElementRing.coefficients W) S) {X : Fields M}
variable (B : RightModule h A.fields X)

include B in
theorem linear_to_of_basis {g : M} (G : Linear h (TwoElementRing.coefficients W).carrier (FreeModule.fields (TwoElementRing.coefficients W) P.basis) (ContractedMonoidRing.restrict (S:=S) (TwoElementRing.coefficients W) X) g)
    (comm : ∀ s : Point (r:=r) S.basis, ∀ x : Point (r:=r) P.basis,
      h.value g (h.bin E.B.table (basisVector (TwoElementRing.coefficients W) s).1 (basisVector (TwoElementRing.coefficients W) x).1) =
      h.bin (X 3) (basisVector (TwoElementRing.coefficients W) s).1 (h.value g (basisVector (TwoElementRing.coefficients W) x).1)) : Linear h (A.fields 0) E.fields X g := by
  let Y := ContractedMonoidRing.restrict (S:=S) (TwoElementRing.coefficients W) X
  have CY := ContractedMonoidRing.restrict_module (TwoElementRing.coefficients W) A B
  have L := E.module A
  let left (a x : M) := h.value g (h.bin E.B.table a x)
  let right (a x : M) := h.bin (X 3) a (h.value g x)
  have cf := (h.classMap_const g).apply h h.classMap_id
  have memL (s : ContractedMonoidRing.V (TwoElementRing.coefficients W) S) (v : Vector (TwoElementRing.coefficients W) P.basis) : r (left s.1 v.1) (Y 0) :=
    h.value_mem G.func (h.bin_mem L.smul_func s.2 v.2)
  have memR (s : ContractedMonoidRing.V (TwoElementRing.coefficients W) S) (v : Vector (TwoElementRing.coefficients W) P.basis) : r (right s.1 v.1) (Y 0) :=
    h.bin_mem B.smul_func s.2 (h.value_mem G.func v.2)
  have atBasis (a : ContractedMonoidRing.V (TwoElementRing.coefficients W) S) (i : Point (r:=r) P.basis) :
      left a.1 (basisVector (TwoElementRing.coefficients W) i).1 = right a.1 (basisVector (TwoElementRing.coefficients W) i).1 := by
    let v := basisVector (TwoElementRing.coefficients W) i
    have F : TwoElementRing.MapValues W S.basis Y (fun s => left s v.1) :=
      ⟨(((h.classMap_const E.B.table).apply h h.classMap_id).apply h (h.classMap_const v.1)).comp h cf,fun s => memL s v,fun s t =>
        (congrArg (h.value g) (L.add_smul _ s.2 _ t.2 _ v.2)).trans
        (G.map_add _ (h.bin_mem L.smul_func s.2 v.2) _ (h.bin_mem L.smul_func t.2 v.2))⟩
    have J : TwoElementRing.MapValues W S.basis Y (fun s => right s v.1) :=
      ⟨((h.classMap_const (X 3)).apply h h.classMap_id).apply h (h.classMap_const _),fun s => memR s v,fun s t =>
        B.add_smul _ s.2 _ t.2 _ (h.value_mem G.func v.2)⟩
    exact F.ext W CY J (fun s => comm s i) a
  refine ⟨G.func,G.map_add,fun a ha x hx => ?_⟩
  let s : ContractedMonoidRing.V (TwoElementRing.coefficients W) S := ⟨a,ha⟩
  have F : TwoElementRing.MapValues W P.basis Y (left a) :=
    ⟨((h.classMap_const (h.value E.B.table a)).apply h h.classMap_id).comp h cf,memL s,fun v w =>
      (congrArg (h.value g) (L.smul_add _ ha _ v.2 _ w.2)).trans
      (G.map_add _ (h.bin_mem L.smul_func ha v.2) _ (h.bin_mem L.smul_func ha w.2))⟩
  have J : TwoElementRing.MapValues W P.basis Y (right a) :=
    ⟨(h.classMap_const (h.value (X 3) a)).apply h cf,memR s,fun v w =>
      (congrArg (h.value (h.value (X 3) a)) (G.map_add _ v.2 _ w.2)).trans
      (B.smul_add _ ha _ (h.value_mem G.func v.2) _ (h.value_mem G.func w.2))⟩
  exact F.ext W CY J (fun i => atBasis s i) ⟨x,hx⟩

include B in
theorem hom_ext_to {f g : M} (ff : Linear h (A.fields 0) E.fields X f) (fg : Linear h (A.fields 0) E.fields X g)
    (eq : ∀ i : Point (r:=r) P.basis, h.value f (basisVector (TwoElementRing.coefficients W) i).1 = h.value g (basisVector (TwoElementRing.coefficients W) i).1) : f=g := by
  apply h.function_ext ff.func fg.func
  intro x hx
  exact linear_eq_of_support (TwoElementRing.coefficients W) (ContractedMonoidRing.restrict_module (TwoElementRing.coefficients W) A B) (ContractedMonoidRing.restrict_linear (TwoElementRing.coefficients W) A E ff)
    (ContractedMonoidRing.restrict_linear (TwoElementRing.coefficients W) A E fg) ⟨x,hx⟩ (fun i _ => eq i)

include B in
theorem hom_to_of_values {t : M} (ft : IsFunction r P.carrier (X 0) t) (tz : h.value t P.zero = X 1)
    (comm : ∀ s, r s S.carrier → ∀ x, r x P.carrier →
      h.value t (P.act s x) = h.bin (X 3) (ContractedMonoidRing.elem (TwoElementRing.coefficients W) S s) (h.value t x)) :
    ∃! g, Linear h (A.fields 0) E.fields X g ∧ ∀ x, r x P.carrier → h.value g (P.elem (TwoElementRing.coefficients W) x) = h.value t x := by
  let Y := ContractedMonoidRing.restrict (S:=S) (TwoElementRing.coefficients W) X
  have CY := ContractedMonoidRing.restrict_module (TwoElementRing.coefficients W) A B
  obtain ⟨_,a,fa,ev,_⟩ := ((h.classMap_const t).apply h h.classMap_id).onSet h P.basis
  have fa' : IsFunction r P.basis (Y 0) a := h.IsFunction_of_values fa (fun x hx => (ev x hx).symm ▸ h.value_mem ft ((P.nonzero _).1 hx).1)
  let g := lift (TwoElementRing.coefficients W) P.basis Y a
  have G := lift_spec (TwoElementRing.coefficients W) CY fa'
  have val (x : M) (hx : r x P.carrier) : h.value g (P.elem (TwoElementRing.coefficients W) x) = h.value t x := by
    by_cases e : x=P.zero
    · subst x
      rw [elem,if_pos rfl,tz]
      exact G.1.map_zero h (FreeModule.module (TwoElementRing.coefficients W) P.basis) CY
    · rw [elem,if_neg e]
      have xb := (P.nonzero _).2 ⟨hx,e⟩
      exact (G.2 _ xb).trans (ev _ xb)
  have lg : Linear h (A.fields 0) E.fields X g := by
    apply E.linear_to_of_basis W A B G.1
    intro i x
    have si := ((S.nonzero _).1 i.2).1
    have xi := ((P.nonzero _).1 x.2).1
    rw [← ContractedMonoidRing.vector_basis (TwoElementRing.coefficients W) S i si,← P.vector_basis (TwoElementRing.coefficients W) x xi]
    have act := (E.B.value (ContractedMonoidRing.vector (TwoElementRing.coefficients W) S i.1 si) (P.vector (TwoElementRing.coefficients W) x.1 xi)).trans
      (congrArg Subtype.val (E.on_action _ si _ xi))
    exact (congrArg (h.value g) act).trans ((val _ (P.closed si xi)).trans
      ((comm i.1 si x.1 xi).trans (congrArg (h.bin (X 3) _) (val _ xi).symm)))
  refine ⟨g,⟨lg,val⟩,?_⟩
  rintro f ⟨lf,vf⟩
  apply E.hom_ext_to W A B lf lg
  intro x
  have hx := ((P.nonzero _).1 x.2).1
  rw [← P.vector_basis (TwoElementRing.coefficients W) x hx]
  exact (vf _ hx).trans (val _ hx).symm

end Extension
end
end Cotorsion.GBC.InternalModule.PointedRightAction
