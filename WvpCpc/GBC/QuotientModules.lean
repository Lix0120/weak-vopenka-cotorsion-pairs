import WvpCpc.GBC.Cosets
import WvpCpc.GBC.BinaryQuotient
import WvpCpc.GBC.ProjectionModule

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
variable (h)
/-- Descent of an internal map along an internal surjection. -/
theorem surjection_desc {U V W p f : M} (hp : IsFunction r U V p) (onto : ∀ x, r x V → ∃ a, r a U ∧ h.value p a = x)
    (hf : IsFunction r U W f) (resp : ∀ x, r x U → ∀ y, r y U → h.value p x = h.value p y → h.value f x = h.value f y) :
    ∃! g, IsFunction r V W g ∧ ∀ x, r x U → h.value g (h.value p x) = h.value f x := by
  let v := Expr.var (A := ℕ)
  let φ : SetFormula 0 := .exIn 5 (v 2) (.conj (.eq (.app (v 3) (v 5)) (v 1)) (.eq (v 0) (.app (v 4) (v 5))))
  let σ : ℕ → Expr (Fin 5) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4)
  let Q (x y : M) := ∃ a, r a U ∧ h.value p a = x ∧ y = h.value f a
  have HQ := h.graph_of_formula φ Fin.elim0 (fun i => Fin.elim0 i) σ ![U,p,f] Q (fun _ _ => Iff.rfl)
  obtain ⟨g,hg,eg⟩ := h.map_of_relation V W HQ (fun x hx => by
    obtain ⟨a,ha,rfl⟩ := onto x hx
    exact ⟨h.value f a,⟨h.value_mem hf ha,a,ha,rfl,rfl⟩,fun z ⟨_,y,hy,e,ez⟩ => ez.trans (resp y hy a ha e)⟩)
  have ev (a : M) (ha : r a U) : h.value g (h.value p a) = h.value f a := by
    obtain ⟨z,hz,e,eq⟩ := eg _ (h.value_mem hp ha)
    exact eq.trans (resp _ hz _ ha e)
  refine ⟨g,⟨hg,ev⟩,fun t ht => h.function_ext ht.1 hg (fun x hx => ?_)⟩
  obtain ⟨a,ha,rfl⟩ := onto x hx
  exact (ht.2 _ ha).trans (ev _ ha).symm

end Model

namespace InternalModule
variable {R : RingFields M} {X Y : Fields M} {S q : M}

structure QuotientModule (R : RingFields M) (X : Fields M) (S : M) (Y : Fields M) (q : M) : Prop where
  module : RightModule h R Y
  linear : Linear h (R 0) X Y q
  onto : ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value q x = y
  fibers : ∀ x, r x (X 0) → ∀ y, r y (X 0) → (h.value q x = h.value q y ↔ ∃ s, r s S ∧ x = h.bin (X 2) s y)

theorem Closed.quotient_exists (cl : Closed (h:=h) S R X) (ring : RingAxioms h R) (src : RightModule h R X) :
    ∃ (Y : Fields M) (q : M), QuotientModule (h:=h) R X S Y q := by
  let E := cosetRelation h X S
  let V := h.quotient (X 0) E
  let q := h.quotientMap (X 0) E
  have qf : IsFunction r (X 0) V q := h.quotientMap_function _ _
  have qt (y : M) (hy : r y V) : ∃ x, r x (X 0) ∧ h.value q x = y := by
    obtain ⟨x,hx,ey⟩ := h.mem_quotient.1 hy
    exact ⟨x,hx,(h.quotientMap_value hx).trans ey.symm⟩
  have eqv {x y : M} (hx : r x (X 0)) (hy : r y (X 0)) : h.value q x = h.value q y ↔ r (h.opair x y) E := by
    rw [show h.value q x = _ from h.quotientMap_value hx,show h.value q y = _ from h.quotientMap_value hy]
    exact h.relationClass_eq (cl.cosetSetoid ring src) hx hy
  obtain ⟨add,addF,ea⟩ := h.binary_desc qf qt qf qt qf src.add_func (fun x hx y hy a ha b hb ex ey =>
    (eqv (h.bin_mem src.add_func hx hy) (h.bin_mem src.add_func ha hb)).2 (cl.coset_add src ((eqv hx ha).1 ex) ((eqv hy hb).1 ey)))
  have ontoId (a : M) (ha : r a (R 0)) : ∃ b, r b (R 0) ∧ h.value (h.identity (R 0)) b = a := ⟨a,ha,h.identity_value ha⟩
  obtain ⟨smul,smulF,es⟩ := h.binary_desc (h.identity_function (R 0)) ontoId qf qt qf src.smul_func (fun a ha x hx b hb y hy e ey => by
    have ab := (h.identity_value ha).symm.trans (e.trans (h.identity_value hb))
    subst b
    exact (eqv (h.bin_mem src.smul_func ha hx) (h.bin_mem src.smul_func ha hy)).2 (cl.coset_smul src ha ((eqv hx hy).1 ey)))
  let Y : Fields M := ![V,h.value q (X 1),add,smul]
  have lin : Linear h (R 0) X Y q := ⟨qf,fun x hx y hy => (ea x hx y hy).symm,fun a ha x hx => by
    simpa [Y,h.identity_value ha] using (es a ha x hx).symm⟩
  refine ⟨Y,q,RightModule.of_projection ring src lin qt rfl addF smulF,lin,qt,fun x hx y hy => ?_⟩
  exact (eqv hx hy).trans ⟨fun e => (mem_cosetRelation.1 e).2.2,fun H => mem_cosetRelation.2 ⟨hx,hy,H⟩⟩

namespace QuotientModule
variable (Q : QuotientModule (h:=h) R X S Y q)
include Q

theorem kernel (src : RightModule h R X) (cl : Closed (h:=h) S R X) {x : M} (hx : r x (X 0)) :
    h.value q x = Y 1 ↔ r x S := by
  rw [← Q.linear.map_zero h src Q.module,Q.fibers _ hx _ src.zero_mem]
  constructor
  · rintro ⟨s,hs,e⟩
    rw [src.comm _ (cl.subset _ hs) _ src.zero_mem,src.zero_add _ (cl.subset _ hs)] at e
    exact e ▸ hs
  · intro hs
    exact ⟨x,hs,by rw [src.comm _ hx _ src.zero_mem,src.zero_add _ hx]⟩

/-- The internal universal property of the quotient of a right module by a submodule. -/
theorem desc (src : RightModule h R X) (cl : Closed (h:=h) S R X) {Z : Fields M} (tgt : RightModule h R Z) {f : M}
    (lin : Linear h (R 0) X Z f) (kill : ∀ x, r x S → h.value f x = Z 1) :
    ∃! g, Linear h (R 0) Y Z g ∧ ∀ x, r x (X 0) → h.value g (h.value q x) = h.value f x := by
  have resp (x : M) (hx : r x (X 0)) (y : M) (hy : r y (X 0)) (eq : h.value q x = h.value q y) : h.value f x = h.value f y := by
    obtain ⟨s,hs,ex⟩ := (Q.fibers x hx y hy).1 eq
    rw [ex,lin.map_add _ (cl.subset _ hs) _ hy,kill _ hs,tgt.zero_add _ (h.value_mem lin.func hy)]
  obtain ⟨g,⟨hg,eg⟩,uniq⟩ := h.surjection_desc Q.linear.func Q.onto lin.func resp
  refine ⟨g,⟨⟨hg,fun a ha b hb => ?_,fun a ha b hb => ?_⟩,eg⟩,fun t ht => uniq t ⟨ht.1.func,ht.2⟩⟩
  · obtain ⟨x,hx,rfl⟩ := Q.onto a ha
    obtain ⟨y,hy,rfl⟩ := Q.onto b hb
    rw [← Q.linear.map_add _ hx _ hy,eg _ (h.bin_mem src.add_func hx hy),eg _ hx,eg _ hy,lin.map_add _ hx _ hy]
  · obtain ⟨x,hx,rfl⟩ := Q.onto b hb
    rw [← Q.linear.map_smul _ ha _ hx,eg _ (h.bin_mem src.smul_func ha hx),eg _ hx,lin.map_smul _ ha _ hx]

end QuotientModule
end InternalModule
end Cotorsion.GBC
