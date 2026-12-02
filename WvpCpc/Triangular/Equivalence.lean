import WvpCpc.Triangular.FullyFaithful

namespace Cotorsion.Triangular

open CategoryTheory MulOpposite
universe u v
variable {R : Type u} [Ring R]

/-- Restriction of scalars along the diagonal R → T. -/
private def Restriction (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) := M

private instance (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) : AddCommGroup (Restriction M) :=
  inferInstanceAs (AddCommGroup M)

private instance (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) : Module Rᵐᵒᵖ (Restriction M) :=
  Module.compHom M (diag (R := R)).op

private def right {M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ} (x : Restriction M) (a : Triangular R) :
    Restriction M := op a • (x : M)

private theorem right_mul {M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ} (x : Restriction M)
    (a b : Triangular R) : right (right x a) b = right x (a*b) :=
  (mul_smul (op b) (op a) (x : M)).symm

private theorem right_add {M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ} (x : Restriction M)
    (a b : Triangular R) : right x (a+b) = right x a + right x b := add_smul _ _ _

private def CommDiag (a : Triangular R) := ∀ r : R, diag r * a = a * diag r

private def piece (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) (e : Triangular R) (hc : CommDiag e) :
    Submodule Rᵐᵒᵖ (Restriction M) where
  carrier := {x | right x e = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := (smul_add (op e) (x : M) y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r x hx := by
    change right (right x (diag r.unop)) e = right x (diag r.unop)
    rw [right_mul, hc, ← right_mul, show right x e = x from hx]

private theorem comm₀₀ : CommDiag (e₀₀ : Triangular R) := by intro r; ext <;> simp [diag, e₀₀]
private theorem comm₁₁ : CommDiag (e₁₁ : Triangular R) := by intro r; ext <;> simp [diag, e₁₁]
private theorem comm₂₂ : CommDiag (e₂₂ : Triangular R) := by intro r; ext <;> simp [diag, e₂₂]

private def pieceMap (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ)
    {e f : Triangular R} {he : CommDiag e} {hf : CommDiag f}
    (a : Triangular R) (h : a * f = a) (hc : CommDiag a) :
    piece M e he →ₗ[Rᵐᵒᵖ] piece M f hf where
  toFun x := ⟨right x.val a, (right_mul x.val a f).trans (congrArg (right x.val) h)⟩
  map_add' x y := Subtype.ext (smul_add (op a) (x.val : M) y.val)
  map_smul' r x := by
    apply Subtype.ext
    change right (right x.val (diag r.unop)) a = right (right x.val a) (diag r.unop)
    rw [right_mul, right_mul, hc]

/-- The complex Me₀₀ → Me₁₁ → Me₂₂ of a right module over the matrix quotient. -/
def moduleComplex (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) : ShortComplex (ModuleCat.{v} Rᵐᵒᵖ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (pieceMap M (he := comm₀₀) (hf := comm₁₁) e₀₁
      (by ext <;> simp [e₀₁, e₁₁]) (by intro r; ext <;> simp [e₀₁, diag])))
    (ModuleCat.ofHom (pieceMap M (he := comm₁₁) (hf := comm₂₂) e₁₂
      (by ext <;> simp [e₁₂, e₂₂]) (by intro r; ext <;> simp [e₁₂, diag])))
    (by
      ext x
      change right (right x.val e₀₁) e₁₂ = 0
      rw [right_mul, e₀₁_mul_e₁₂]
      exact zero_smul _ _)

private def project (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) (e : Triangular R) (hc : CommDiag e)
    (h : e * e = e) (x : M) : piece M e hc :=
  ⟨right x e, (right_mul x e e).trans (congrArg (right (M := M) x) h)⟩

/-- The projections to the three idempotent summands of M. -/
def splitMap (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) : M →ₗ[(Triangular R)ᵐᵒᵖ]
    Total (moduleComplex M) where
  toFun x := (project M e₀₀ comm₀₀ (by ext <;> simp [e₀₀]) x,
    project M e₁₁ comm₁₁ (by ext <;> simp [e₁₁]) x,
    project M e₂₂ comm₂₂ (by ext <;> simp [e₂₂]) x)
  map_add' x y := by
    apply Prod.ext (Subtype.ext (smul_add _ x y))
    exact Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y))
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      change right (right x a.unop) e₀₀ = right (right x e₀₀) (diag a.unop.r00)
      rw [right_mul, right_mul]
      congr 1
      ext <;> simp [e₀₀, diag]
    · apply Prod.ext
      · apply Subtype.ext
        change right (right x a.unop) e₁₁ =
          right (right (right x e₀₀) e₀₁) (diag a.unop.r01) + right (right x e₁₁) (diag a.unop.r11)
        simp only [right_mul, ← right_add]
        congr 1
        ext <;> simp [e₀₀, e₀₁, e₁₁, diag]
      · apply Subtype.ext
        change right (right x a.unop) e₂₂ =
          right (right (right x e₁₁) e₁₂) (diag a.unop.r12) + right (right x e₂₂) (diag a.unop.r22)
        simp only [right_mul, ← right_add]
        congr 1
        ext <;> simp [e₁₁, e₁₂, e₂₂, diag]

private def assemble (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) (x : Total (moduleComplex M)) : M :=
  x.1.val + x.2.1.val + x.2.2.val

private theorem right_zero_of_orthogonal {M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ}
    {e f : Triangular R} {he : CommDiag e} (x : piece M e he) (h : e * f = 0) :
    right x.val f = 0 := by
  calc
    right x.val f = right (right x.val e) f := congrArg (fun y => right y f) x.property.symm
    _ = right x.val (e*f) := right_mul _ _ _
    _ = 0 := by rw [h]; exact zero_smul _ _

theorem splitMap_bijective (M : ModuleCat.{v} (Triangular R)ᵐᵒᵖ) :
    Function.Bijective (splitMap M) := by
  constructor
  · apply Function.LeftInverse.injective (g := assemble M)
    intro x
    change right x e₀₀ + right x e₁₁ + right x e₂₂ = x
    rw [← right_add, ← right_add, show e₀₀ + e₁₁ + e₂₂ = (1 : Triangular R) by
      ext <;> simp [e₀₀, e₁₁, e₂₂]]
    exact one_smul _ _
  · rintro ⟨x,y,z⟩
    refine ⟨x.val + y.val + z.val, ?_⟩
    have add (a b c : Restriction M) (e : Triangular R) :
        right (a+b+c) e = right a e + right b e + right c e := by
      change op e • ((a : M) + b + c) = _
      rw [smul_add, smul_add]
      rfl
    have xx : right x.val e₀₀ = x.val := x.property
    have yy : right y.val e₁₁ = y.val := y.property
    have zz : right z.val e₂₂ = z.val := z.property
    apply Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change right (x.val + y.val + z.val) e₀₀ = x.val
      rw [add, xx, right_zero_of_orthogonal y (by ext <;> simp [e₀₀, e₁₁]),
        right_zero_of_orthogonal z (by ext <;> simp [e₀₀, e₂₂]), add_zero, add_zero]
    · change right (x.val + y.val + z.val) e₁₁ = y.val
      rw [add, yy, right_zero_of_orthogonal x (by ext <;> simp [e₁₁, e₀₀]),
        right_zero_of_orthogonal z (by ext <;> simp [e₁₁, e₂₂]), zero_add, add_zero]
    · change right (x.val + y.val + z.val) e₂₂ = z.val
      rw [add, zz, right_zero_of_orthogonal x (by ext <;> simp [e₂₂, e₀₀]),
        right_zero_of_orthogonal y (by ext <;> simp [e₂₂, e₁₁]), zero_add, zero_add]

instance (R : Type u) [Ring R] : (complexToModule.{u,v} R).EssSurj where
  mem_essImage M := ⟨moduleComplex M, ⟨(LinearEquiv.ofBijective (splitMap M)
    (splitMap_bijective M)).symm.toModuleIso⟩⟩

instance (R : Type u) [Ring R] : (complexToModule.{u,v} R).IsEquivalence where

/-- Lemma 4.2. Three-term complexes of right R-modules are equivalent to right T-modules. -/
noncomputable def complexEquivalence (R : Type u) [Ring R] :
    ShortComplex (ModuleCat.{v} Rᵐᵒᵖ) ≌ ModuleCat.{v} (Triangular R)ᵐᵒᵖ :=
  (complexToModule R).asEquivalence

end Cotorsion.Triangular
