import WvpCpc.GBC.CoherentEndHom
import WvpCpc.GBC.CoherentRegular
import WvpCpc.GBC.SurjectiveMaps
import WvpCpc.GBC.QuotientModules
import Mathlib.CategoryTheory.Preadditive.Basic

namespace Cotorsion.GBC
open CategoryTheory InternalModule InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- The category of material right R-modules. The morphisms are the elements of
the set Hom(X,Y) in the model. -/
structure MaterialModuleCat (h : Model r classes) (R : RingFields M) where
  fields : Fields M
  module : RightModule h R fields

namespace MaterialModuleCat
noncomputable section
variable {R : RingFields M}

abbrev Hom (X Y : MaterialModuleCat h R) := (homs_additive X.module Y.module).Element

theorem linear {X Y : MaterialModuleCat h R} (f : Hom X Y) :
    Linear h (R 0) X.fields Y.fields f.1 := mem_homs.1 f.2

instance : Category (MaterialModuleCat h R) where
  Hom := Hom
  id X := ⟨_,mem_homs.2 (Linear.identity h X.fields X.module)⟩
  comp {X _ _} f g := ⟨_,mem_homs.2 (Linear.compose h X.module (linear f) (linear g))⟩
  id_comp f := Subtype.ext (Model.identity_compose_values (linear f).func)
  comp_id f := Subtype.ext (Model.compose_identity_values (linear f).func)
  assoc f g k := Subtype.ext (Model.compose_assoc_values (linear f).func (linear g).func (linear k).func)

theorem comp_val {X Y Z : MaterialModuleCat h R} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1=h.compose f.1 g.1 := rfl

instance : Preadditive (MaterialModuleCat h R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ Y Z f k g := Subtype.ext ((congrArg (h.compose · g.1) (addition_eq f.2 k.2)).trans
    ((sum_comp Y.module Z.module (linear f) (linear k) (linear g)).trans (addition_eq (f ≫ g).2 (k ≫ g).2).symm))
  comp_add _ _ Z f g k := Subtype.ext ((congrArg (h.compose f.1) (addition_eq g.2 k.2)).trans
    ((comp_sum Z.module (linear f) (linear g) (linear k)).trans (addition_eq (f ≫ g).2 (f ≫ k).2).symm))

theorem hom_ext {X Y : MaterialModuleCat h R} {f g : X ⟶ Y}
    (eqn : ∀ x, r x (X.fields 0) → h.value f.1 x=h.value g.1 x) : f=g :=
  Subtype.ext (h.function_ext (linear f).func (linear g).func eqn)

theorem mono_of_injective {X Y : MaterialModuleCat h R} (f : X ⟶ Y)
    (inj : Wilson.Injection h (X.fields 0) (Y.fields 0) f.1) : Mono f where
  right_cancellation g k eqn := hom_ext (fun x mx => inj.inj _ (h.value_mem (linear g).func mx) _ (h.value_mem (linear k).func mx)
    ((h.compose_value (linear g).func mx).symm.trans ((congrArg (fun t : _ ⟶ Y => h.value t.1 x) eqn).trans (h.compose_value (linear k).func mx))))

theorem epi_of_surjective {X Y : MaterialModuleCat h R} (f : X ⟶ Y)
    (sur : Wilson.Surjection h (X.fields 0) (Y.fields 0) f.1) : Epi f where
  left_cancellation g k eqn := by
    apply hom_ext
    intro y my
    obtain ⟨x,mx,rfl⟩ := sur.onto y my
    exact (h.compose_value (linear f).func mx).symm.trans ((congrArg (fun t : X ⟶ _ => h.value t.1 x) eqn).trans
      (h.compose_value (linear f).func mx))

theorem mono_iff_injective (rr : RingAxioms h R) {X Y : MaterialModuleCat h R} (f : X ⟶ Y) :
    Mono f ↔ Wilson.Injection h (X.fields 0) (Y.fields 0) f.1 := by
  refine ⟨fun m => ⟨(linear f).func,?_⟩,mono_of_injective f⟩
  intro x mx y my eqn
  let U : MaterialModuleCat h R := ⟨rightRegular h R,rightRegular_module h rr⟩
  obtain ⟨a,⟨A,ea⟩,_⟩ := rightRegular_hom h rr X.module mx
  obtain ⟨b,⟨B,eb⟩,_⟩ := rightRegular_hom h rr X.module my
  let p : U ⟶ X := ⟨a,mem_homs.2 A⟩
  let q : U ⟶ X := ⟨b,mem_homs.2 B⟩
  have same : p ≫ f=q ≫ f := by
    apply Subtype.ext
    apply (rightRegular_hom h rr Y.module (h.value_mem (linear f).func mx)).unique
    · exact ⟨linear (p ≫ f),(h.compose_value A.func rr.one_mem).trans (congrArg (h.value f.1) ea)⟩
    · exact ⟨linear (q ≫ f),(h.compose_value B.func rr.one_mem).trans ((congrArg (h.value f.1) eb).trans eqn.symm)⟩
  exact ea.symm.trans ((congrArg (fun t : U ⟶ X => h.value t.1 (R 2)) (m.right_cancellation p q same)).trans eb)

theorem range_closed {X Y : MaterialModuleCat h R} (f : X ⟶ Y) :
    Closed (h:=h) (h.image f.1 (X.fields 0)) R Y.fields := by
  have top : Closed (h:=h) (X.fields 0) R X.fields :=
    ⟨fun _ mx => mx,X.module.zero_mem,fun _ mx _ my => h.bin_mem X.module.add_func mx my,
      fun _ ms _ mx => h.bin_mem X.module.smul_func ms mx⟩
  exact top.image X.module Y.module (linear f)

theorem zero_val {X Y : MaterialModuleCat h R} {x : M} (mx : r x (X.fields 0)) :
    h.value (0 : X ⟶ Y).1 x=Y.fields 1 := constantMap_value h _ mx

theorem epi_iff_surjective (rr : RingAxioms h R) {X Y : MaterialModuleCat h R} (f : X ⟶ Y) :
    Epi f ↔ Wilson.Surjection h (X.fields 0) (Y.fields 0) f.1 := by
  refine ⟨fun e => ⟨(linear f).func,?_⟩,epi_of_surjective f⟩
  let cl := range_closed f
  obtain ⟨Z,q,Q⟩ := cl.quotient_exists rr Y.module
  let V : MaterialModuleCat h R := ⟨Z,Q.module⟩
  let g : Y ⟶ V := ⟨q,mem_homs.2 Q.linear⟩
  have comp : f ≫ g=f ≫ 0 := by
    apply hom_ext
    intro x mx
    have mf := h.value_mem (linear f).func mx
    exact (h.compose_value (linear f).func mx).trans (((Q.kernel Y.module cl mf).2 (h.mem_image.2 ⟨x,mx,rfl⟩)).trans
      ((zero_val (Y:=V) mf).symm.trans (h.compose_value (linear f).func mx).symm))
  have eqn := e.left_cancellation g 0 comp
  intro y my
  apply h.mem_image.1
  exact (Q.kernel Y.module cl my).1 ((congrArg (fun t : Y ⟶ V => h.value t.1 y) eqn).trans (zero_val my))

end
end MaterialModuleCat
end Cotorsion.GBC
