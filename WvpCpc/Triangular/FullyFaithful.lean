import WvpCpc.Triangular.Complex
import Mathlib.LinearAlgebra.Prod

namespace Cotorsion.Triangular

open CategoryTheory MulOpposite
universe u v
variable {R : Type u} [Ring R] {M N : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)}

private abbrev Triple (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) := M.X₁ × M.X₂ × M.X₃

/-- Restriction of a morphism of triangular modules to the scalar diagonal. -/
private def diagonalLinear (f : (complexToModule R).obj M ⟶ (complexToModule R).obj N) :
    Triple M →ₗ[Rᵐᵒᵖ] Triple N where
  toFun x := f.hom x
  map_add' x y := f.hom.map_add x y
  map_smul' r x := by
    have h := f.hom.map_smul (op (diag r.unop)) x
    change f.hom (act M (diag r.unop) x) = act N (diag r.unop) (f.hom x) at h
    simpa [act, diag] using h

private def complexMap (f : (complexToModule R).obj M ⟶ (complexToModule R).obj N) : M ⟶ N := by
  let g := diagonalLinear f
  let a := (LinearMap.fst Rᵐᵒᵖ N.X₁ (N.X₂ × N.X₃)).comp
    (g.comp (LinearMap.inl Rᵐᵒᵖ M.X₁ (M.X₂ × M.X₃)))
  let b := ((LinearMap.fst Rᵐᵒᵖ N.X₂ N.X₃).comp (LinearMap.snd Rᵐᵒᵖ N.X₁ _)).comp
    ((g.comp (LinearMap.inr Rᵐᵒᵖ M.X₁ _)).comp (LinearMap.inl Rᵐᵒᵖ M.X₂ M.X₃))
  let c := ((LinearMap.snd Rᵐᵒᵖ N.X₂ N.X₃).comp (LinearMap.snd Rᵐᵒᵖ N.X₁ _)).comp
    ((g.comp (LinearMap.inr Rᵐᵒᵖ M.X₁ _)).comp (LinearMap.inr Rᵐᵒᵖ M.X₂ M.X₃))
  refine ShortComplex.homMk (ModuleCat.ofHom a) (ModuleCat.ofHom b) (ModuleCat.ofHom c) ?_ ?_
  · ext x
    have h := f.hom.map_smul (op e₀₁) ((x,0,0) : Total M)
    change f.hom (act M e₀₁ (x,0,0)) = act N e₀₁ (f.hom (x,0,0)) at h
    simpa [act, e₀₁] using (congrArg (fun t : Total N => t.2.1) h).symm
  · ext y
    have h := f.hom.map_smul (op e₁₂) ((0,y,0) : Total M)
    change f.hom (act M e₁₂ (0,y,0)) = act N e₁₂ (f.hom (0,y,0)) at h
    simpa [act, e₁₂] using (congrArg (fun t : Total N => t.2.2) h).symm

instance (R : Type u) [Ring R] : (complexToModule.{u,v} R).Full where
  map_surjective {M N} f := by
    refine ⟨complexMap f, ?_⟩
    ext x
    have h (e : Triangular R) : f.hom (act M e x) = act N e (f.hom x) :=
      f.hom.map_smul (op e) x
    apply Prod.ext
    · simpa [act, e₀₀] using congrArg (fun t : Total N => t.1) (h e₀₀)
    · apply Prod.ext
      · simpa [act, e₁₁] using congrArg (fun t : Total N => t.2.1) (h e₁₁)
      · simpa [act, e₂₂] using congrArg (fun t : Total N => t.2.2) (h e₂₂)

instance (R : Type u) [Ring R] : (complexToModule.{u,v} R).Faithful where
  map_injective {M N} f g h := by
    have eqv (x : Total M) := congrArg (fun p : (complexToModule R).obj M ⟶
      (complexToModule R).obj N => p.hom x) h
    apply ShortComplex.hom_ext
    · ext x; exact congrArg (fun t : Total N => t.1) (eqv (x,0,0))
    · ext y; exact congrArg (fun t : Total N => t.2.1) (eqv (0,y,0))
    · ext z; exact congrArg (fun t : Total N => t.2.2) (eqv (0,0,z))

end Cotorsion.Triangular
