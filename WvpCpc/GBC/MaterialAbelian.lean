import WvpCpc.GBC.MaterialKernels
import WvpCpc.GBC.ProductModules
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

namespace Cotorsion.GBC.MaterialModuleCat
open CategoryTheory CategoryTheory.Limits InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable (A : RingAxioms h R)
noncomputable section

include A in
theorem binaryProduct (X Y : MaterialModuleCat h R) : HasBinaryProduct X Y := by
  let P := (product_exists A X.module Y.module).some
  let V : MaterialModuleCat h R := ⟨P.obj,P.module⟩
  let fst : V ⟶ X := ⟨P.fst,mem_homs.2 P.fst_linear⟩
  let snd : V ⟶ Y := ⟨P.snd,mem_homs.2 P.snd_linear⟩
  let s := BinaryFan.mk fst snd
  let lift {W : MaterialModuleCat h R} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ V :=
    let d := P.lift W.fields W.module f.1 g.1 (linear f) (linear g)
    ⟨d.choose,mem_homs.2 d.choose_spec.1.1⟩
  have val {W : MaterialModuleCat h R} (f : W ⟶ X) (g : W ⟶ Y) (x : M) (mx : r x (W.fields 0)) :=
    (P.lift W.fields W.module f.1 g.1 (linear f) (linear g)).choose_spec.1.2 x mx
  refine ⟨⟨s,BinaryFan.IsLimit.mk s (@lift) (fun f g => hom_ext fun x mx =>
    (h.compose_value (linear (lift f g)).func mx).trans (val f g x mx).1)
    (fun f g => hom_ext fun x mx => (h.compose_value (linear (lift f g)).func mx).trans (val f g x mx).2) ?_⟩⟩
  intro W f g m e₁ e₂
  apply Subtype.ext
  apply (P.lift W.fields W.module f.1 g.1 (linear f) (linear g)).choose_spec.2 m.1
  refine ⟨linear m,fun x mx => ?_⟩
  exact ⟨(h.compose_value (linear m).func mx).symm.trans (congrArg (fun t : W ⟶ X => h.value t.1 x) e₁),
    (h.compose_value (linear m).func mx).symm.trans (congrArg (fun t : W ⟶ Y => h.value t.1 x) e₂)⟩

include A in
theorem finiteProducts : HasFiniteProducts (MaterialModuleCat h R) := by
  letI := hasKernels A
  let U : MaterialModuleCat h R := ⟨rightRegular h R,rightRegular_module h A⟩
  have zero : Limits.kernel.ι (𝟙 U)=0 := by simpa only [Category.comp_id] using Limits.kernel.condition (𝟙 U)
  letI : HasZeroObject (MaterialModuleCat h R) :=
    ⟨⟨_,IsZero.of_mono_eq_zero (Limits.kernel.ι (𝟙 U)) zero⟩⟩
  letI : ∀ {X Y : MaterialModuleCat h R}, HasLimit (pair X Y) := fun {X Y} => binaryProduct A X Y
  letI := hasBinaryProducts_of_hasLimit_pair (MaterialModuleCat h R)
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- In every GBC model the category of material right modules over a ring is abelian. -/
def abelian : Abelian (MaterialModuleCat h R) where
  toPreadditive := inferInstance
  toIsNormalMonoCategory := normalMonoCategory A
  toIsNormalEpiCategory := normalEpiCategory A
  has_finite_products := finiteProducts A
  has_kernels := hasKernels A
  has_cokernels := hasCokernels A

end
end Cotorsion.GBC.MaterialModuleCat
