import WvpCpc.Forcing.ModuleAction
import WvpCpc.Forcing.ModuleEpi
import WvpCpc.Forcing.LocalLift
import WvpCpc.Grothendieck

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits Opposite
universe u
noncomputable section
variable {P : Type u} [Preorder P] (R : Sheaf (denseTopology P) RingCat.{u})
attribute [local instance] Types.instFunLike Types.instConcreteCategory

local instance : (denseTopology P).PreservesSheafification (forget AddCommGrp.{u}) :=
  GrothendieckTopology.instPreservesSheafification _ _

theorem sections_surjective {M N : SheafOfModules.{u} R} (e : M ⟶ N) [Epi e] (p : P) :
    Function.Surjective (e.val.app (op p)) := by
  let T := SheafOfModules.toSheaf R
  let G := sheafCompose (denseTopology P) (forget AddCommGrp.{u})
  letI : Sheaf.IsLocallySurjective (T.map e) := locally_surjective _ _ e
  letI : Sheaf.IsLocallySurjective (G.map (T.map e)) := inferInstanceAs
    (Sheaf.IsLocallySurjective ((sheafCompose _ (forget AddCommGrp.{u})).map (T.map e)))
  exact DenseSite.surjective_of_locally_surjective (G.map (T.map e)) p

theorem free_projective (p : P) : Projective (generators (denseTopology P) R p) := by
  constructor
  intro M N f e he
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 R.val)
  let F := (PresheafOfModules.free R.val).obj (yoneda.obj p)
  let φ := a.homEquiv F N f
  let x : N.val.obj (op p) := PresheafOfModules.freeYonedaEquiv φ
  obtain ⟨y,hy⟩ := sections_surjective R e p x
  let ψ : F ⟶ M.val := PresheafOfModules.freeYonedaEquiv.symm y
  refine ⟨(a.homEquiv F M).symm ψ,(a.homEquiv F N).injective ?_⟩
  rw [Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]
  apply PresheafOfModules.freeYonedaEquiv.injective
  exact (PresheafOfModules.freeYonedaEquiv_comp ψ e.val).trans
    ((congrArg (e.val.app (op p)) (Equiv.apply_symm_apply PresheafOfModules.freeYonedaEquiv y)).trans hy)

theorem enoughProjectives : EnoughProjectives (SheafOfModules.{u} R) := by
  let U := ∐ (generators (denseTopology P) R)
  letI (p : P) : Projective (generators (denseTopology P) R p) := free_projective R p
  letI : Projective U := inferInstanceAs (Projective (∐ (generators (denseTopology P) R)))
  have sep : IsSeparator U := (generators_separating _ R).isSeparator_coproduct
  constructor
  intro M
  let V := fun _ : U ⟶ M => U
  letI : Epi (Sigma.desc fun f : U ⟶ M => f) := (isSeparator_iff_epi U).1 sep M
  exact ⟨{ p := ∐ V, f := Sigma.desc fun f : U ⟶ M => f }⟩

end
end Cotorsion.Forcing
