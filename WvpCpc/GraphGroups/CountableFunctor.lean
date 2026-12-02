import WvpCpc.GraphGroups.Countable
import WvpCpc.GraphGroups.CornerEnd

namespace Cotorsion.CountableGraph
open CategoryTheory

universe u

/-- The free basis consisting of 1 and the arrows of Γ. -/
noncomputable def basis :
    Basis (Option (CategoryRing.Arrow CountableGraph)) ℤ (CategoryRing.ring CountableGraph) :=
  Basis.ofRepr (((CategoryRing.additiveEquiv CountableGraph).symm.trans
    (FreeAbelianGroup.equivFinsupp _)).toIntLinearEquiv)

noncomputable def parameters :=
  (CornerGroup.exists_parameters (CategoryRing.ring CountableGraph) mk_categoryRing_le_continuum).choose

theorem parameters_independent : AlgebraicIndependent ℤ parameters :=
  (CornerGroup.exists_parameters (CategoryRing.ring CountableGraph) mk_categoryRing_le_continuum).choose_spec

noncomputable abbrev M := CornerGroup.group basis parameters

private noncomputable def rightIntModule (N : Type*) [AddCommGroup N] : Module ℤᵐᵒᵖ N :=
  Module.compHom N (RingEquiv.toOpposite ℤ).symm.toRingHom

noncomputable def module : ModuleCat.{u} ℤᵐᵒᵖ :=
  letI := rightIntModule (ULift.{u} M)
  ModuleCat.of ℤᵐᵒᵖ (ULift.{u} M)

/-- Additive endomorphisms of M as endomorphisms of a right ℤ-module. -/
noncomputable def endEquiv : AddMonoid.End M ≃+* End module.{u} := by
  letI := rightIntModule (ULift.{u} M)
  let toHom (f : AddMonoid.End M) : End module.{u} := ModuleCat.ofHom {
    toFun x := ⟨f x.down⟩
    map_add' x y := congrArg ULift.up (map_add f x.down y.down)
    map_smul' z x := congrArg ULift.up (f.map_zsmul x.down z.unop) }
  let fromHom (f : End module.{u}) : AddMonoid.End M := {
    toFun x := (f.hom (ULift.up x)).down
    map_zero' := congrArg ULift.down f.hom.map_zero
    map_add' x y := congrArg ULift.down (f.hom.map_add (ULift.up x) (ULift.up y)) }
  exact { toFun := toHom, invFun := fromHom, left_inv := fun _ => AddMonoidHom.ext fun _ => rfl
          right_inv := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
          map_add' := fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
          map_mul' := fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

/-- Corner's representation of the category ring of Γ. -/
noncomputable def realization : CategoryRing.ring CountableGraph ≃+* End module.{u} :=
  (CornerGroup.endEquiv basis parameters parameters_independent).trans endEquiv

/-- The graph-to-group functor on the small category of countable graphs. -/
noncomputable def groupFunctor : CountableGraph ⥤ ModuleCat.{u} ℤᵐᵒᵖ :=
  CategoryRing.imageFunctor realization

/-- Przeździecki, Lemma 3.7, for all countable graph codes. -/
theorem groupFunctor_bijective (X Y : CountableGraph) :
    Function.Bijective (linearize groupFunctor.{u} X Y) :=
  CategoryRing.imageFunctor_hom_bijective realization X Y

end Cotorsion.CountableGraph
