import WvpCpc.Triangular
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

namespace Cotorsion.Triangular

open CategoryTheory MulOpposite
universe u v
variable {R : Type u} [Ring R]

/-- The direct sum of the three terms of the complex. -/
def Total (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) := M.X₁ × M.X₂ × M.X₃

instance (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) : AddCommGroup (Total M) :=
  inferInstanceAs (AddCommGroup (M.X₁ × M.X₂ × M.X₃))

/-- The right action of the triangular matrix quotient in Lemma 4.2. -/
def act (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (a : Triangular R) (x : Total M) : Total M :=
  (op a.r00 • x.1,
    op a.r01 • M.f.hom x.1 + op a.r11 • x.2.1,
    op a.r12 • M.g.hom x.2.1 + op a.r22 • x.2.2)

private theorem complex_zero (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (x : M.X₁) :
    M.g.hom (M.f.hom x) = 0 :=
  congrArg (fun f : M.X₁ ⟶ M.X₃ => f.hom x) M.zero

instance (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) : SMul (Triangular R)ᵐᵒᵖ (Total M) :=
  ⟨fun a x => act M a.unop x⟩

theorem smul_total (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) (a : (Triangular R)ᵐᵒᵖ)
    (x : Total M) : a • x = act M a.unop x := rfl

instance (M : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ)) : Module (Triangular R)ᵐᵒᵖ (Total M) where
  one_smul x := by rcases x with ⟨x,y,z⟩; simp [smul_total, act]
  zero_smul x := by rcases x with ⟨x,y,z⟩; simp [smul_total, act]
  smul_zero a := by
    change act M a.unop (0,0,0) = (0,0,0)
    simp [act]
  smul_add a x y := by
    rcases x with ⟨x₀,x₁,x₂⟩; rcases y with ⟨y₀,y₁,y₂⟩
    change act M a.unop (_,_,_) = act M a.unop _ + act M a.unop _
    simp [act, Total, smul_add, add_add_add_comm]
  add_smul a b x := by
    rcases x with ⟨x,y,z⟩
    change act M (a + b).unop _ = act M a.unop _ + act M b.unop _
    simp [act, Total, add_smul, add_add_add_comm]
  mul_smul a b x := by
    rcases x with ⟨x,y,z⟩
    simp [smul_total, act, add_smul, smul_add, ← mul_smul, complex_zero, add_assoc, add_left_comm,
      add_comm]

def complexToModule (R : Type u) [Ring R] :
    ShortComplex (ModuleCat.{v} Rᵐᵒᵖ) ⥤ ModuleCat.{v} (Triangular R)ᵐᵒᵖ where
  obj M := ModuleCat.of _ (Total M)
  map {M N} f := ModuleCat.ofHom {
    toFun := fun x : Total M => ((f.τ₁.hom x.1, f.τ₂.hom x.2.1, f.τ₃.hom x.2.2) : Total N)
    map_add' := fun x y => by
      apply Prod.ext (map_add _ _ _); exact Prod.ext (map_add _ _ _) (map_add _ _ _)
    map_smul' := fun a x => by
      have h₁ := congrArg (fun g : M.X₁ ⟶ N.X₂ => g.hom x.1) f.comm₁₂
      have h₂ := congrArg (fun g : M.X₂ ⟶ N.X₃ => g.hom x.2.1) f.comm₂₃
      change N.f.hom (f.τ₁.hom x.1) = f.τ₂.hom (M.f.hom x.1) at h₁
      change N.g.hom (f.τ₂.hom x.2.1) = f.τ₃.hom (M.g.hom x.2.1) at h₂
      change (_,_,_) = act N a.unop _
      simp [smul_total, act, h₁, h₂] }
  map_id _ := rfl
  map_comp _ _ := rfl

end Cotorsion.Triangular
