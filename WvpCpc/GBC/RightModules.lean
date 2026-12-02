import WvpCpc.GBC.Algebra
import WvpCpc.GBC.Extensions

namespace Cotorsion.GBC
open InverseSystem.Material ModuleCode
universe u
noncomputable section
namespace RingCode

/-- Left scalar multiplication by S gives right modules over the presented ring R. -/
structure OppositePresentation (R : RingCode.{u}) (S : Type u) [Ring S] [ScalarCarrier S] : Prop where
  carrier_eq : ScalarCarrier.carrier S = R.carrier
  val_zero : (ScalarCarrier.presentation (S := S)).val 0 = R.zero
  val_one : (ScalarCarrier.presentation (S := S)).val 1 = R.one
  val_add : ∀ x y : S, (ScalarCarrier.presentation (S := S)).val (x+y) = bin R.add ((ScalarCarrier.presentation (S := S)).val x) ((ScalarCarrier.presentation (S := S)).val y)
  val_mul : ∀ x y : S, (ScalarCarrier.presentation (S := S)).val (x*y) = bin R.mul ((ScalarCarrier.presentation (S := S)).val y) ((ScalarCarrier.presentation (S := S)).val x)

def oppositeCarrier (R : RingCode.{u}) : ScalarCarrier (Members R.carrier)ᵐᵒᵖ :=
  ⟨R.carrier,⟨MulOpposite.opEquiv.symm.toEmbedding.trans (memberVal R.carrier),
    fun _ => ⟨fun h => by obtain ⟨a,rfl⟩ := exists_memberVal h; exact ⟨MulOpposite.op a,rfl⟩,
      fun ⟨a,e⟩ => e ▸ memberVal_mem _ a.unop⟩⟩⟩

theorem Axioms.oppositePresentation {R : RingCode.{u}} (h : R.Axioms) :
    letI := h.ring
    letI := oppositeCarrier R
    OppositePresentation R (Members R.carrier)ᵐᵒᵖ := by
  letI := h.ring
  letI := oppositeCarrier R
  constructor
  · rfl
  · exact h.toAdditiveAxioms.val_zero
  · exact h.val_one
  · exact fun x y => h.toAdditiveAxioms.val_add x.unop y.unop
  · exact fun x y => h.val_mul y.unop x.unop

/-- The ring with multiplication reversed in the scalar type S. -/
def ofOpposite (S : Type u) [Ring S] : RingCode.{u} :=
  ⟨InverseSystem.Material.carrier S,element (0 : S),element (1 : S),InverseSystem.Material.binary (·+· : S → S → S),
    InverseSystem.Material.binary (fun x y : S => y*x)⟩

theorem ofOpposite_presentation (S : Type u) [Ring S] : (ofOpposite S).OppositePresentation S :=
  ⟨rfl,rfl,rfl,fun _ _ => (app_binary _ _ _).symm,fun x y => (app_binary (fun a b : S => b*a) y x).symm⟩

theorem ofOpposite_axioms (S : Type u) [Ring S] : (ofOpposite S).Axioms := by
  let P := SetPresentation.canonical S
  have quant (p : ZFSet.{u} → Prop) : (∀ x ∈ InverseSystem.Material.carrier S,p x) ↔ ∀ x : S,p (element x) := P.forall_mem p
  have ex (p : ZFSet.{u} → Prop) : (∃ x ∈ InverseSystem.Material.carrier S,p x) ↔ ∃ x : S,p (element x) := P.exists_mem p
  constructor
  · constructor
    · exact P.val_mem 0
    · exact SetPresentation.binary_isFunc _
    · simp only [ofOpposite,quant,bin,app_binary,add_assoc,implies_true]
    · simp only [ofOpposite,quant,bin,app_binary,zero_add,implies_true]
    · simp only [ofOpposite,quant,ex,bin,app_binary]
      exact fun x => ⟨-x,by rw [neg_add_cancel]⟩
    · simp only [ofOpposite,quant,bin,app_binary]
      exact fun x y => congrArg element (add_comm x y)
  · exact P.val_mem 1
  · exact SetPresentation.binary_isFunc _
  · simp only [ofOpposite,quant,bin,app_binary,mul_assoc,implies_true]
  · simp only [ofOpposite,quant,bin,app_binary,mul_one,implies_true]
  · simp only [ofOpposite,quant,bin,app_binary,one_mul,implies_true]
  · simp only [ofOpposite,quant,bin,app_binary,add_mul,implies_true]
  · simp only [ofOpposite,quant,bin,app_binary,mul_add,implies_true]

end RingCode
namespace ModuleCode

structure RightAxioms (R : RingCode.{u}) (X : ModuleCode.{u}) extends AdditiveAxioms X.carrier X.zero X.add : Prop where
  smul_func : ZFSet.IsFunc R.carrier (ZFSet.funs X.carrier X.carrier) X.smul
  one_smul : ∀ x ∈ X.carrier, bin X.smul R.one x = x
  mul_smul : ∀ r ∈ R.carrier, ∀ s ∈ R.carrier, ∀ x ∈ X.carrier,
    bin X.smul (bin R.mul s r) x = bin X.smul r (bin X.smul s x)
  smul_add : ∀ r ∈ R.carrier, ∀ x ∈ X.carrier, ∀ y ∈ X.carrier,
    bin X.smul r (bin X.add x y) = bin X.add (bin X.smul r x) (bin X.smul r y)
  smul_zero : ∀ r ∈ R.carrier, bin X.smul r X.zero = X.zero
  add_smul : ∀ r ∈ R.carrier, ∀ s ∈ R.carrier, ∀ x ∈ X.carrier,
    bin X.smul (bin R.add r s) x = bin X.add (bin X.smul r x) (bin X.smul s x)
  zero_smul : ∀ x ∈ X.carrier, bin X.smul R.zero x = X.zero

variable {R : RingCode.{u}} {X : ModuleCode.{u}} {S : Type u} [Ring S] [ScalarCarrier S]
private abbrev scal := ScalarCarrier.presentation (S := S)

theorem Presentation.rightAxioms {M : ModuleCat.{u} S} (P : X.Presentation M) (r : R.OppositePresentation S) : RightAxioms R X := by
  have quant (p : ZFSet.{u} → Prop) : (∀ s ∈ R.carrier,p s) ↔ ∀ s : S,p (scal.val s) := r.carrier_eq ▸ scal.forall_mem p
  constructor
  · constructor
    · exact P.val_zero ▸ P.val_mem 0
    · exact P.add_isFunc
    · simp only [P.forall_mem,← P.val_add,add_assoc,implies_true]
    · simp only [P.forall_mem,← P.val_zero,← P.val_add,zero_add,implies_true]
    · simp only [P.forall_mem,P.exists_mem,← P.val_zero,← P.val_add]
      exact fun x => ⟨-x,by rw [neg_add_cancel]⟩
    · simp only [P.forall_mem,← P.val_add]
      exact fun x y => congrArg P.val (add_comm x y)
  · exact r.carrier_eq ▸ P.smul_isFunc
  · simp only [P.forall_mem,← r.val_one,← P.val_smul,one_smul,implies_true]
  · simp only [quant,P.forall_mem,← r.val_mul,← P.val_smul,mul_smul,implies_true]
  · simp only [quant,P.forall_mem,← P.val_add,← P.val_smul,smul_add,implies_true]
  · simp only [quant,← P.val_zero,← P.val_smul,smul_zero,implies_true]
  · simp only [quant,P.forall_mem,← r.val_add,← P.val_add,← P.val_smul,add_smul,implies_true]
  · simp only [P.forall_mem,← r.val_zero,← P.val_zero,← P.val_smul,zero_smul,implies_true]

namespace RightAxioms
variable (h : RightAxioms R X) (r : R.OppositePresentation S)
private abbrev P := SetPresentation.material X.carrier

def action := scal.binary P P X.smul (r.carrier_eq.symm ▸ h.smul_func)

theorem val_action (s : S) (x : Members X.carrier) : P.val (h.action r s x) = bin X.smul (scal.val s) (P.val x) :=
  scal.val_binary P P _ _ _ _

include h r in
theorem isModule : IsModule S X := by
  letI := h.toAdditiveAxioms.group
  have vm (s : S) : scal.val s ∈ R.carrier := r.carrier_eq ▸ scal.val_mem s
  letI act : Module S (Members X.carrier) := {
    smul := h.action r
    one_smul := fun x => P.val.injective (by
      change P.val (h.action r 1 x) = P.val x
      rw [h.val_action,r.val_one,h.one_smul _ (P.val_mem x)])
    mul_smul := fun s t x => P.val.injective (by
      change P.val (h.action r (s*t) x) = P.val (h.action r s (h.action r t x))
      rw [h.val_action,h.val_action,h.val_action,r.val_mul,h.mul_smul _ (vm s) _ (vm t) _ (P.val_mem x)])
    smul_add := fun s x y => P.val.injective (by
      change P.val (h.action r s (h.toAdditiveAxioms.add x y)) = P.val (h.toAdditiveAxioms.add (h.action r s x) (h.action r s y))
      simp only [h.val_action,h.toAdditiveAxioms.val_add]
      exact h.smul_add _ (vm s) _ (P.val_mem x) _ (P.val_mem y))
    smul_zero := fun s => P.val.injective (by
      change P.val (h.action r s h.toAdditiveAxioms.zero) = P.val h.toAdditiveAxioms.zero
      rw [h.val_action,h.toAdditiveAxioms.val_zero,h.smul_zero _ (vm s)])
    add_smul := fun s t x => P.val.injective (by
      change P.val (h.action r (s+t) x) = P.val (h.toAdditiveAxioms.add (h.action r s x) (h.action r t x))
      simp only [h.val_action,h.toAdditiveAxioms.val_add,r.val_add]
      exact h.add_smul _ (vm s) _ (vm t) _ (P.val_mem x))
    zero_smul := fun x => P.val.injective (by
      change P.val (h.action r 0 x) = P.val h.toAdditiveAxioms.zero
      rw [h.val_action,h.toAdditiveAxioms.val_zero,r.val_zero,h.zero_smul _ (P.val_mem x)]) }
  refine ⟨ModuleCat.of S (Members X.carrier),⟨?_⟩⟩
  exact {
    toSetPresentation := P
    add_isFunc := h.add_func
    smul_isFunc := r.carrier_eq.symm ▸ h.smul_func
    val_zero := h.toAdditiveAxioms.val_zero
    val_add := h.toAdditiveAxioms.val_add
    val_smul := h.val_action r }

end RightAxioms

theorem isModule_iff_rightAxioms (r : R.OppositePresentation S) : IsModule S X ↔ RightAxioms R X :=
  ⟨fun ⟨_,⟨P⟩⟩ => P.rightAxioms r,fun h => h.isModule r⟩

end ModuleCode
end
end Cotorsion.GBC
