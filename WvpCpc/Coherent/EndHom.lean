import WvpCpc.Generic.Precover
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Finsupp.LSum

namespace Cotorsion.Coherent
open CategoryTheory LinearMap
universe u
variable {A : Type u} [Ring A] (G : Type u) [AddCommGroup G] [Module A G]
noncomputable section

abbrev Phi (X : Type u) [AddCommGroup X] [Module A X] := G →ₗ[A] X
variable (X : Type u) [AddCommGroup X] [Module A X]
instance : Module (Module.End A G)ᵐᵒᵖ (Phi (A := A) G X) where
  smul s f := (show G →ₗ[A] X from f).comp s.unop
  one_smul _ := LinearMap.comp_id _
  mul_smul _ _ _ := rfl
  smul_zero _ := LinearMap.zero_comp _
  smul_add _ _ _ := rfl
  add_smul _ _ _ := LinearMap.comp_add _ _ _
  zero_smul _ := LinearMap.comp_zero _

def hom (f : Phi (A := A) G X) : G →ₗ[A] X := f
@[simp] theorem hom_smul (s : (Module.End A G)ᵐᵒᵖ) (f : Phi (A := A) G X) (x : G) :
    hom (A := A) G X (s • f) x = hom (A := A) G X f (s.unop x) := rfl

def phiObj (X : ModuleCat.{u} A) := ModuleCat.of (Module.End A G)ᵐᵒᵖ (Phi (A := A) G X)
variable {X}
def post {Y : Type u} [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) :
    Phi (A := A) G X →ₗ[(Module.End A G)ᵐᵒᵖ] Phi (A := A) G Y where
  toFun t := f.comp (hom (A := A) G X t)
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := rfl

def phiMap {X Y : ModuleCat.{u} A} (f : X ⟶ Y) : phiObj G X ⟶ phiObj G Y :=
  ModuleCat.ofHom (post G f.hom)

theorem phiMap_injective {X Y : ModuleCat.{u} A} (f : X ⟶ Y) (hf : Function.Injective f) :
    Function.Injective (phiMap G f) := by
  intro t t' h
  apply LinearMap.ext
  intro v
  exact hf (congrArg (fun a : Phi (A := A) G Y => hom (A := A) G Y a v) h)

def rightRegular : Phi (A := A) G G ≃ₗ[(Module.End A G)ᵐᵒᵖ] Module.End A G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def postEquiv {Y : Type u} [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) :
    Phi (A := A) G X ≃ₗ[(Module.End A G)ᵐᵒᵖ] Phi (A := A) G Y :=
  LinearEquiv.ofLinear (post G e.toLinearMap) (post G e.symm.toLinearMap)
    (LinearMap.ext fun f => LinearMap.ext fun v => e.apply_symm_apply ((hom (A := A) G Y f) v))
    (LinearMap.ext fun f => LinearMap.ext fun v => e.symm_apply_apply ((hom (A := A) G X f) v))

/-- A chosen free cyclic summand of G. -/
structure FreeSummand where
  incl : A →ₗ[A] G
  proj : G →ₗ[A] A
  split : proj.comp incl = LinearMap.id

namespace FreeSummand
variable {G} (d : FreeSummand (A := A) G)

@[simp] theorem proj_incl (a : A) : d.proj (d.incl a) = a := LinearMap.congr_fun d.split a

def rankOne (v : G) : Module.End A G where
  toFun x := d.proj x • v
  map_add' _ _ := by dsimp; rw [map_add,add_smul]
  map_smul' _ _ := by dsimp; rw [map_smul]; exact mul_smul _ _ _

@[simp] theorem rankOne_apply (v x : G) : d.rankOne v x = d.proj x • v := rfl

@[simp] theorem end_mul_rankOne (s : Module.End A G) (v : G) : s * d.rankOne v = d.rankOne (s v) := by
  ext x
  simp

@[simp] theorem rankOne_add (v w : G) : d.rankOne (v+w) = d.rankOne v + d.rankOne w := by ext x; simp [smul_add]
@[simp] theorem rankOne_zero : d.rankOne 0 = 0 := by ext x; simp

def e : Module.End A G := d.rankOne (d.incl 1)
def scalar (a : A) : Module.End A G := d.rankOne (d.incl a)

@[simp] theorem scalar_mul_scalar (a b : A) : d.scalar a * d.scalar b = d.scalar (b*a) := by
  simp [scalar,← d.incl.map_smul]
@[simp] theorem scalar_add (a b : A) : d.scalar (a+b) = d.scalar a + d.scalar b := by simp [scalar]
@[simp] theorem scalar_zero : d.scalar 0 = 0 := by simp [scalar]
@[simp] theorem scalar_one : d.scalar 1 = d.e := rfl
@[simp] theorem rankOne_mul_scalar (v : G) (a : A) : d.rankOne v * d.scalar a = d.rankOne (a • v) := by simp [scalar]

variable (Z : Type u) [AddCommGroup Z] [Module (Module.End A G)ᵐᵒᵖ Z]

def fixed : AddSubgroup Z where
  carrier := {z | MulOpposite.op d.e • z = z}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => (smul_add _ x y).trans (congrArg₂ (·+·) hx hy)
  neg_mem' := fun {x} hx => (smul_neg _ x).trans (congrArg Neg.neg hx)

instance : Module A (d.fixed Z) where
  smul a z := ⟨MulOpposite.op (d.scalar a) • z.val,by
    change MulOpposite.op d.e • (MulOpposite.op (d.scalar a) • z.val) = _
    rw [← mul_smul,← MulOpposite.op_mul,← d.scalar_one,d.scalar_mul_scalar,one_mul]⟩
  one_smul z := Subtype.ext z.prop
  mul_smul a b z := Subtype.ext (by change MulOpposite.op (d.scalar (a*b)) • z.val = _; rw [← d.scalar_mul_scalar b a,MulOpposite.op_mul,mul_smul]; rfl)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  zero_smul z := Subtype.ext (by change MulOpposite.op (d.scalar 0) • z.val = 0; simp)
  add_smul a b z := Subtype.ext (by change MulOpposite.op (d.scalar (a+b)) • z.val = _; rw [d.scalar_add,MulOpposite.op_add,add_smul]; rfl)

def fromElement (x : X) : Phi (A := A) G X where
  toFun v := d.proj v • x
  map_add' _ _ := by dsimp; rw [map_add, add_smul]
  map_smul' _ _ := by dsimp; rw [map_smul]; exact mul_smul _ _ _

def evaluation : d.fixed (Phi (A := A) G X) ≃ₗ[A] X where
  toFun t := hom (A := A) G X t.val (d.incl 1)
  invFun x := ⟨d.fromElement x, by
    apply LinearMap.ext
    intro v
    change d.proj (d.proj v • d.incl 1) • x = d.proj v • x
    simp⟩
  left_inv v := Subtype.ext (LinearMap.ext fun t => by
    have he := congrArg (fun h : Phi (A := A) G X => hom (A := A) G X h t) v.prop
    change hom (A := A) G X v.val (d.proj t • d.incl 1) = _ at he
    rw [map_smul] at he
    exact he)
  right_inv x := by change d.proj (d.incl 1) • x = x; rw [d.proj_incl,one_smul]
  map_add' _ _ := rfl
  map_smul' a v := by
    change hom (A := A) G X v.val (d.proj (d.incl 1) • d.incl a) = a • hom (A := A) G X v.val (d.incl 1)
    rw [d.proj_incl,one_smul,← (hom (A := A) G X v.val).map_smul,← d.incl.map_smul]
    simp

end FreeSummand
end
end Cotorsion.Coherent
