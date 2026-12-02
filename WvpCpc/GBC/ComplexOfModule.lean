import WvpCpc.GBC.ComplexPieces
import WvpCpc.GBC.ComplexPoints

namespace Cotorsion.GBC.InternalModule.Complex.Pieces
open CategoryTheory MulOpposite
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R) {X : Fields M} (B : RightModule h (TriangularRing.fields (h:=h) R) X)

def differential (X : Fields M) (i : Fin 3) (e : Triangular A.Elements) := h.restrict (h.value (X 3) ((triangularPresentation A).val e)) (carrier A X i)

include B in
theorem differential_func (i : Fin 3) (e : Triangular A.Elements) : IsFunction r (carrier A X i) (X 0) (differential A X i e) :=
  h.restrict_function (fun _ mx=>h.bin_mem B.smul_func ((triangularPresentation A).mem e) ((mem_carrier A).1 mx).1)

theorem differential₀_value (v : (Q A B).X₁) : h.value (differential A X 0 Triangular.e₀₁) (val A B 0 v)=val A B 1 ((Q A B).f.hom v) :=
  h.restrict_value _ (val_mem A B (i:=0) v)

theorem differential₁_value (v : (Q A B).X₂) : h.value (differential A X 1 Triangular.e₁₂) (val A B 1 v)=val A B 2 ((Q A B).g.hom v) :=
  h.restrict_value _ (val_mem A B (i:=1) v)

def complex : Complex h R where
  X₁ := fields A X 0
  X₂ := fields A X 1
  X₃ := fields A X 2
  m₁ := module A B 0
  m₂ := module A B 1
  m₃ := module A B 2
  f := differential A X 0 Triangular.e₀₁
  g := differential A X 1 Triangular.e₁₂
  lf := (presentation A B 0).material_linear (presentation A B 1) (Q A B).f.hom (differential_func A B 0 _) (differential₀_value A B)
  lg := (presentation A B 1).material_linear (presentation A B 2) (Q A B).g.hom (differential_func A B 1 _) (differential₁_value A B)
  zero := by
    intro x mx
    obtain ⟨v,rfl⟩ := ((presentation A B 0).members x).1 mx
    have eq : (Q A B).g.hom ((Q A B).f.hom v)=0 :=
      congrArg (fun f : (Q A B).X₁ ⟶ (Q A B).X₃ => f.hom v) (Q A B).zero
    exact (congrArg (h.value (differential A X 1 Triangular.e₁₂)) (differential₀_value A B v)).trans
      ((differential₁_value A B _).trans ((congrArg (val A B 2) eq).trans (presentation A B 2).zero.symm))

def termEquiv (i : Fin 3) : term A B i ≃ₗ[A.Elementsᵐᵒᵖ] pointModule A (module A B i) where
  toFun x := ⟨val A B i x,val_mem A B x⟩
  invFun x := (presentation A B i).decode x.2
  left_inv x := (presentation A B i).inj ((presentation A B i).val_decode (val_mem A B x))
  right_inv x := Subtype.ext ((presentation A B i).val_decode x.2)
  map_add' x y := Subtype.ext ((presentation A B i).add x y).symm
  map_smul' s x := Subtype.ext ((presentation A B i).smul s.unop x).symm

private def termHom (i : Fin 3) : term A B i ⟶ pointModule A (module A B i) := ModuleCat.ofHom (X:=term A B i) (Y:=pointModule A (module A B i)) (termEquiv A B i).toLinearMap

def chain : Q A B ⟶ (complex A B).points A :=
  ShortComplex.homMk (termHom A B 0) (termHom A B 1)
    (termHom A B 2)
    (ModuleCat.hom_ext (LinearMap.ext (fun x=>Subtype.ext (differential₀_value A B x))))
    (ModuleCat.hom_ext (LinearMap.ext (fun x=>Subtype.ext (differential₁_value A B x))))

end
end Cotorsion.GBC.InternalModule.Complex.Pieces
