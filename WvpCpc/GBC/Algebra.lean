import WvpCpc.GBC.Modules
import Mathlib.Algebra.Ring.MinimalAxioms

namespace Cotorsion.GBC
open InverseSystem.Material ModuleCode
universe u
noncomputable section

namespace SetPresentation
variable {X Y Z : ZFSet.{u}} {A B C : Type u}

def get (P : SetPresentation X A) (x : ZFSet.{u}) (h : x ∈ X) : A := ((P.mem_iff x).1 h).choose

@[simp] theorem val_get (P : SetPresentation X A) (x : ZFSet.{u}) (h : x ∈ X) : P.val (P.get x h) = x :=
  ((P.mem_iff x).1 h).choose_spec

theorem app_mem {f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f) {x : ZFSet.{u}} (hx : x ∈ X) : app f x ∈ Y := by
  obtain ⟨y,hy,hu⟩ := hf.2 x hx
  have e : app f x = y := ZFSet.ext (fun z => ⟨fun hz => by
    obtain ⟨y',hy',hzy⟩ := mem_app.1 hz
    exact hu _ hy' ▸ hzy,fun hz => mem_app.2 ⟨_,hy,hz⟩⟩)
  exact e.symm ▸ (ZFSet.pair_mem_prod.1 (hf.1 hy)).2

def binary (P : SetPresentation X A) (Q : SetPresentation Y B) (T : SetPresentation Z C)
    (b : ZFSet.{u}) (hb : ZFSet.IsFunc X (ZFSet.funs Y Z) b) (a : A) (a' : B) : C :=
  T.get (bin b (P.val a) (Q.val a')) (app_mem (ZFSet.mem_funs.1 (app_mem hb (P.val_mem a))) (Q.val_mem a'))

@[simp] theorem val_binary (P : SetPresentation X A) (Q : SetPresentation Y B) (T : SetPresentation Z C)
    (b : ZFSet.{u}) (hb : ZFSet.IsFunc X (ZFSet.funs Y Z) b) (a : A) (a' : B) :
    T.val (P.binary Q T b hb a a') = bin b (P.val a) (Q.val a') := T.val_get _ _

end SetPresentation

/-- The additive group axioms with quantifiers over elements of the material carrier. -/
structure AdditiveAxioms (v z a : ZFSet.{u}) : Prop where
  zero_mem : z ∈ v
  add_func : ZFSet.IsFunc v (ZFSet.funs v v) a
  assoc : ∀ x ∈ v, ∀ y ∈ v, ∀ t ∈ v, bin a (bin a x y) t = bin a x (bin a y t)
  zero_add : ∀ x ∈ v, bin a z x = x
  inverse : ∀ x ∈ v, ∃ y ∈ v, bin a y x = z
  comm : ∀ x ∈ v, ∀ y ∈ v, bin a x y = bin a y x

namespace AdditiveAxioms
variable {v z a : ZFSet.{u}} (h : AdditiveAxioms v z a)
private abbrev P (v : ZFSet.{u}) := SetPresentation.material v

def zero := (P v).get z h.zero_mem
def add := (P v).binary (P v) (P v) a h.add_func
def neg (x : Members v) := (P v).get (h.inverse _ ((P v).val_mem x)).choose (h.inverse _ ((P v).val_mem x)).choose_spec.1

theorem val_zero : (P v).val h.zero = z := (P v).val_get _ _
theorem val_add (x y : Members v) : (P v).val (h.add x y) = bin a ((P v).val x) ((P v).val y) := (P v).val_binary _ _ _ _ _ _
theorem val_neg (x : Members v) : bin a ((P v).val (h.neg x)) ((P v).val x) = z := by
  rw [neg,SetPresentation.val_get]
  exact (h.inverse _ ((P v).val_mem x)).choose_spec.2

def group : AddCommGroup (Members v) := by
  letI : Zero (Members v) := ⟨h.zero⟩
  letI : Add (Members v) := ⟨h.add⟩
  letI : Neg (Members v) := ⟨h.neg⟩
  letI : AddGroup (Members v) := AddGroup.ofLeftAxioms
    (fun x y t => (P v).val.injective (by
      change (P v).val (h.add (h.add x y) t) = (P v).val (h.add x (h.add y t))
      simpa only [h.val_add] using h.assoc _ ((P v).val_mem x) _ ((P v).val_mem y) _ ((P v).val_mem t)))
    (fun x => (P v).val.injective (by
      change (P v).val (h.add h.zero x) = (P v).val x
      rw [h.val_add,h.val_zero,h.zero_add _ ((P v).val_mem x)]))
    (fun x => (P v).val.injective (by
      change (P v).val (h.add (h.neg x) x) = (P v).val h.zero
      rw [h.val_add,h.val_neg,h.val_zero]))
  exact {add_comm := fun x y => (P v).val.injective (by
    change (P v).val (h.add x y) = (P v).val (h.add y x)
    rw [h.val_add,h.val_add,h.comm _ ((P v).val_mem x) _ ((P v).val_mem y)])}

end AdditiveAxioms

/-- A ring signature over a material carrier. Multiplication has its usual order. -/
structure RingCode where
  carrier : ZFSet.{u}
  zero : ZFSet.{u}
  one : ZFSet.{u}
  add : ZFSet.{u}
  mul : ZFSet.{u}

namespace RingCode

structure Axioms (R : RingCode.{u}) extends AdditiveAxioms R.carrier R.zero R.add : Prop where
  one_mem : R.one ∈ R.carrier
  mul_func : ZFSet.IsFunc R.carrier (ZFSet.funs R.carrier R.carrier) R.mul
  mul_assoc : ∀ x ∈ R.carrier, ∀ y ∈ R.carrier, ∀ z ∈ R.carrier, bin R.mul (bin R.mul x y) z = bin R.mul x (bin R.mul y z)
  one_mul : ∀ x ∈ R.carrier, bin R.mul R.one x = x
  mul_one : ∀ x ∈ R.carrier, bin R.mul x R.one = x
  left_distrib : ∀ x ∈ R.carrier, ∀ y ∈ R.carrier, ∀ z ∈ R.carrier,
    bin R.mul x (bin R.add y z) = bin R.add (bin R.mul x y) (bin R.mul x z)
  right_distrib : ∀ x ∈ R.carrier, ∀ y ∈ R.carrier, ∀ z ∈ R.carrier,
    bin R.mul (bin R.add x y) z = bin R.add (bin R.mul x z) (bin R.mul y z)

variable {S : Type u} [Ring S] [ScalarCarrier S]

structure Presentation (R : RingCode.{u}) (S : Type u) [Ring S] [ScalarCarrier S] : Prop where
  carrier_eq : ScalarCarrier.carrier S = R.carrier
  val_zero : (ScalarCarrier.presentation (S := S)).val 0 = R.zero
  val_one : (ScalarCarrier.presentation (S := S)).val 1 = R.one
  val_add : ∀ x y : S, (ScalarCarrier.presentation (S := S)).val (x+y) = bin R.add ((ScalarCarrier.presentation (S := S)).val x) ((ScalarCarrier.presentation (S := S)).val y)
  val_mul : ∀ x y : S, (ScalarCarrier.presentation (S := S)).val (x*y) = bin R.mul ((ScalarCarrier.presentation (S := S)).val x) ((ScalarCarrier.presentation (S := S)).val y)

namespace Axioms
variable {R : RingCode.{u}} (h : R.Axioms)
private abbrev P := SetPresentation.material R.carrier

def one := P.get R.one h.one_mem
def mul := P.binary P P R.mul h.mul_func

theorem val_one : P.val h.one = R.one := P.val_get _ _
theorem val_mul (x y : Members R.carrier) : P.val (h.mul x y) = bin R.mul (P.val x) (P.val y) := P.val_binary _ _ _ _ _ _

def ring : Ring (Members R.carrier) := by
  letI := h.toAdditiveAxioms.group
  letI : One (Members R.carrier) := ⟨h.one⟩
  letI : Mul (Members R.carrier) := ⟨h.mul⟩
  apply Ring.ofMinimalAxioms add_assoc zero_add neg_add_cancel
  all_goals intros; apply P.val.injective
  · rename_i x y z
    change P.val (h.mul (h.mul x y) z) = P.val (h.mul x (h.mul y z))
    simp only [h.val_mul]
    exact h.mul_assoc _ (P.val_mem _) _ (P.val_mem _) _ (P.val_mem _)
  · rename_i x
    change P.val (h.mul h.one x) = P.val x
    rw [h.val_mul,h.val_one,h.one_mul _ (P.val_mem _)]
  · rename_i x
    change P.val (h.mul x h.one) = P.val x
    rw [h.val_mul,h.val_one,h.mul_one _ (P.val_mem _)]
  · rename_i x y z
    change P.val (h.mul x (h.toAdditiveAxioms.add y z)) = P.val (h.toAdditiveAxioms.add (h.mul x y) (h.mul x z))
    simp only [h.val_mul,h.toAdditiveAxioms.val_add]
    exact h.left_distrib _ (P.val_mem _) _ (P.val_mem _) _ (P.val_mem _)
  · rename_i x y z
    change P.val (h.mul (h.toAdditiveAxioms.add x y) z) = P.val (h.toAdditiveAxioms.add (h.mul x z) (h.mul y z))
    simp only [h.val_mul,h.toAdditiveAxioms.val_add]
    exact h.right_distrib _ (P.val_mem _) _ (P.val_mem _) _ (P.val_mem _)

def scalarCarrier (R : RingCode.{u}) : ScalarCarrier (Members R.carrier) := ⟨R.carrier,P⟩

theorem presentation : @Presentation R (Members R.carrier) h.ring (scalarCarrier R) := by
  letI := h.ring
  letI := scalarCarrier R
  constructor
  · rfl
  · exact h.toAdditiveAxioms.val_zero
  · exact h.val_one
  · exact h.toAdditiveAxioms.val_add
  · exact h.val_mul

end Axioms
end RingCode
end
end Cotorsion.GBC
