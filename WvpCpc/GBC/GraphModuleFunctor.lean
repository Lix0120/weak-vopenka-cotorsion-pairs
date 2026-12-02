import WvpCpc.GBC.GraphHomSets
import WvpCpc.GBC.PullbackExtensions

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

/-- A class functor from graphs to right modules in a GBC model. -/
structure GraphModuleFunctor (h : Model r classes) (R : RingFields M) where
  obj : M → Fields M
  arrow : M → M
  obj_class : ∀ i, h.ClassMap (fun X => obj X i)
  arrow_class : h.ClassMap arrow
  module : ∀ X, IsGraph r X → RightModule h R (obj X)
  linear : ∀ X Y f, IsGraph r X → IsGraph r Y → IsGraphHom r X Y f →
    Linear h (R 0) (obj X) (obj Y) (arrow (h.opair X (h.opair Y f)))
  identity : ∀ X, IsGraph r X → arrow (h.opair X (h.opair X (h.identity (h.first X)))) = h.identity (obj X 0)
  comp : ∀ X Y Z f g, IsGraph r X → IsGraph r Y → IsGraph r Z → IsGraphHom r X Y f → IsGraphHom r Y Z g →
    h.compose (arrow (h.opair X (h.opair Y f))) (arrow (h.opair Y (h.opair Z g))) =
      arrow (h.opair X (h.opair Z (h.compose f g)))

namespace GraphModuleFunctor
variable (F : GraphModuleFunctor h R)

abbrev map (X Y f : M) := F.arrow (h.opair X (h.opair Y f))

def system (T : ReverseGraphSystem h) : OrdinalSystem h R where
  obj i := F.obj (T.obj i)
  arrow p := F.map (T.obj (h.second p)) (T.obj (h.first p)) (T.arrow p)
  obj_class a := T.obj_class.comp h (F.obj_class a)
  arrow_class := ((h.classMap_second.comp h T.obj_class).pair h ((h.classMap_first.comp h T.obj_class).pair h T.arrow_class)).comp h F.arrow_class
  module i oi := F.module _ (T.graph i oi)
  linear i j oj ij := by
    simp only [h.first_pair,h.second_pair]
    exact F.linear _ _ _ (T.graph j oj) (T.graph i (ij.elim (Model.ordinal_mem oj) (fun e => e.symm ▸ oj))) (T.hom _ _ oj ij)
  identity i oi := by
    simp only [h.first_pair,h.second_pair]
    change F.map _ _ (T.map i i) = _
    rw [T.identity oi]
    exact F.identity _ (T.graph i oi)
  comp i j k ok jk ij x hx := by
    simp only [h.first_pair,h.second_pair]
    have oj := jk.elim (Model.ordinal_mem ok) (fun e => e.symm ▸ ok)
    have oi := ij.elim (Model.ordinal_mem oj) (fun e => e.symm ▸ oj)
    have f := F.linear _ _ _ (T.graph k ok) (T.graph j oj) (T.hom _ _ ok jk)
    let a := F.map (T.obj k) (T.obj j) (T.map j k)
    let b := F.map (T.obj j) (T.obj i) (T.map i j)
    calc
      h.value b (h.value a x) = h.value (h.compose a b) x := (h.compose_value (g:=b) f.func hx).symm
      _ = h.value (F.map (T.obj k) (T.obj i) (h.compose (T.map j k) (T.map i j))) x :=
        congrArg (fun v => h.value v x) (F.comp _ _ _ _ _ (T.graph k ok) (T.graph j oj) (T.graph i oi) (T.hom _ _ ok jk) (T.hom _ _ oj ij))
      _ = _ := congrArg (fun v => h.value (F.map (T.obj k) (T.obj i) v) x) (T.comp ok jk ij)

def FiniteSupport (N : Wilson.NaturalNumbers h) (I v : M) :=
  IsFunction r I (R 0) v ∧ ∃ word, r word (N.words I) ∧
    ∀ f, r f I → h.value v f ≠ R 1 → r f (h.range word)

/-- Coefficients of the additive isomorphism from the internal group of linear maps
to the internal group of finitely supported functions on graph homomorphisms. -/
structure HomCoefficients (N : Wilson.NaturalNumbers h) (X Y : M) where
  homs : M
  coeffs : M
  code : M
  mem_homs : ∀ f, r f homs ↔ Linear h (R 0) (F.obj X) (F.obj Y) f
  mem_coeffs : ∀ v, r v coeffs ↔ FiniteSupport (R:=R) N (graphHoms h X Y) v
  func : IsFunction r homs coeffs code
  surj : ∀ v, r v coeffs → ∃ f, r f homs ∧ h.value code f=v
  inj : ∀ f, r f homs → ∀ g, r g homs → h.value code f=h.value code g → f=g
  add : ∀ f, r f homs → ∀ g, r g homs → ∀ t, r t homs →
    (∀ x, r x (F.obj X 0) → h.value t x=h.bin (F.obj Y 2) (h.value f x) (h.value g x)) →
    ∀ k, IsGraphHom r X Y k → h.bin code t k=h.bin (R 3) (h.bin code f k) (h.bin code g k)
  basis : ∀ f, IsGraphHom r X Y f → ∀ g, IsGraphHom r X Y g →
    (f=g → h.bin code (F.map X Y f) g=R 2) ∧ (f≠g → h.bin code (F.map X Y f) g=R 1)

def AlmostFull (N : Wilson.NaturalNumbers h) := ∀ X Y, IsGraph r X → IsGraph r Y → Nonempty (F.HomCoefficients N X Y)

namespace HomCoefficients
variable {F} {N : Wilson.NaturalNumbers h} {X Y : M} (H : F.HomCoefficients N X Y)

theorem coeff_function {f : M} (hf : r f H.homs) : IsFunction r (graphHoms h X Y) (R 0) (h.value H.code f) :=
  ((H.mem_coeffs _).1 (h.value_mem H.func hf)).1

theorem zero (ring : RingAxioms h R) (gx : IsGraph r X) (gy : IsGraph r Y) {k : M} (hk : IsGraphHom r X Y k) :
    h.bin H.code (constantMap h (F.obj X 0) (F.obj Y 1)) k=R 1 := by
  let z := constantMap h (F.obj X 0) (F.obj Y 1)
  have hz : r z H.homs := (H.mem_homs _).2 (zero_linear h (F.module _ gx) (F.module _ gy))
  exact ring.cancel_idempotent (h.value_mem (H.coeff_function hz) ((mem_graphHoms h).2 hk))
    (H.add z hz z hz z hz (fun x hx => by simp only [z,constantMap_value h _ hx,(F.module _ gy).zero_add _ (F.module _ gy).zero_mem]) k hk).symm

include H in
theorem map_ne_zero (ring : RingAxioms h R) (ne : R 1≠R 2) (gx : IsGraph r X) (gy : IsGraph r Y) {f : M} (hf : IsGraphHom r X Y f) :
    ∃ x, r x (F.obj X 0) ∧ h.value (F.map X Y f) x ≠ F.obj Y 1 := by
  by_contra! none
  have eq := h.function_ext (F.linear _ _ _ gx gy hf).func (zero_linear h (F.module _ gx) (F.module _ gy)).func
    (fun x hx => (none _ hx).trans (constantMap_value h _ hx).symm)
  exact ne ((H.zero ring gx gy hf).symm.trans (eq ▸ (H.basis f hf f hf).1 rfl))

include H in
theorem eq_zero_of_empty (gx : IsGraph r X) (gy : IsGraph r Y) (empty : ∀ f, ¬IsGraphHom r X Y f)
    {g : M} (hg : Linear h (R 0) (F.obj X) (F.obj Y) g) {x : M} (hx : r x (F.obj X 0)) : h.value g x=F.obj Y 1 := by
  have gf := (H.mem_homs _).2 hg
  have zf := (H.mem_homs _).2 (zero_linear h (F.module _ gx) (F.module _ gy))
  have e := H.inj _ gf _ zf (h.function_ext (H.coeff_function gf) (H.coeff_function zf) (fun f hf => (empty _ ((mem_graphHoms h).1 hf)).elim))
  rw [e,constantMap_value h _ hx]

end HomCoefficients

theorem continuous_no_sections {N : Wilson.NaturalNumbers h} (full : F.AlmostFull N) (ring : RingAxioms h R) (ne : R 1≠R 2)
    (n : ¬ModelWVP r classes) {C : Fin 2 → Set M} (cc : ∀ i, C i ∈ classes) :
    ∃ P : OrdinalSystem h R, P.Continuous ∧ ∀ a, OrdinalIn r a →
      ¬ HasSection h C R (P.obj (h.successor a)) (P.obj a) (P.map a (h.successor a)) := by
  obtain ⟨T⟩ := ReverseGraphSystem.of_not_wvp (h:=h) n
  apply (F.system T).continuous_no_sections ring cc
  · intro a oa
    have o₀ := T.graph _ h.empty_ordinal
    have g := T.graph _ oa
    obtain ⟨H⟩ := full _ _ g o₀
    have le := (h.ordinal_subset h.empty_ordinal oa).1 (fun z hz => (h.not_mem_empty z hz).elim)
    simpa [system,OrdinalSystem.map] using H.map_ne_zero ring ne g o₀ (T.hom _ _ oa le)
  · intro a oa g lin x hx
    have ga := T.graph _ oa
    have os := h.successor_ordinal oa
    have gs := T.graph _ os
    obtain ⟨H⟩ := full _ _ ga gs
    exact H.eq_zero_of_empty ga gs (T.no_up _ _ os ((h.mem_successor _ _).2 (Or.inl rfl))) lin hx

end GraphModuleFunctor
end
end Cotorsion.GBC.InternalModule
