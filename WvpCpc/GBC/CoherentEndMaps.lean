import WvpCpc.GBC.CoherentEndPointMaps
import WvpCpc.GBC.CoherentEndReindex

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable {R : RingFields M} {U X Y Z : Fields M}

structure Coded (A : RightModule h R X) (B : RightModule h R Y) where
  code : M
  linear : Linear h (R 0) X Y code

namespace Coded
variable {A : RightModule h R X} {B : RightModule h R Y} {C : RightModule h R Z}
def eval (F : Coded A B) : A.toAdditive.Element →+ B.toAdditive.Element := additiveMap A B F.linear
def id (A : RightModule h R X) : Coded A A := ⟨_,Linear.identity h X A⟩
def comp (G : Coded B C) (F : Coded A B) : Coded A C := ⟨_,Linear.compose h A F.linear G.linear⟩
def plus (F G : Coded A B) : Coded A B := ⟨_,sumMap_linear A B F.linear G.linear⟩
def neg (F : Coded A B) : Coded A B := ⟨_,Linear.compose h A F.linear (negMap_linear B)⟩
@[simp] theorem eval_id (x : A.toAdditive.Element) : (id A).eval x=x := Subtype.ext (h.identity_value x.2)
@[simp] theorem eval_comp (G : Coded B C) (F : Coded A B) (x : A.toAdditive.Element) :
    (G.comp F).eval x=G.eval (F.eval x) := Subtype.ext (h.compose_value F.linear.func x.2)
@[simp] theorem eval_plus (F G : Coded A B) (x : A.toAdditive.Element) :
    (F.plus G).eval x=F.eval x+G.eval x := Subtype.ext (sumMap_value _ x.2)
@[simp] theorem eval_neg (F : Coded A B) (x : A.toAdditive.Element) : F.neg.eval x=-(F.eval x) := Subtype.ext (h.compose_value F.linear.func x.2)

def fst (P : Product (h:=h) R X Y) (A : RightModule h R X) : Coded P.module A := ⟨_,P.fst_linear⟩
def snd (P : Product (h:=h) R X Y) (B : RightModule h R Y) : Coded P.module B := ⟨_,P.snd_linear⟩
def pair (P : Product (h:=h) R X Y) (F : Coded C A) (G : Coded C B) : Coded C P.module :=
  ⟨(P.lift Z C _ _ F.linear G.linear).choose,(P.lift Z C _ _ F.linear G.linear).choose_spec.1.1⟩
@[simp] theorem eval_pair_fst (P : Product (h:=h) R X Y) (F : Coded C A) (G : Coded C B) (x : C.toAdditive.Element) :
    (fst P A).eval ((pair P F G).eval x)=F.eval x :=
  Subtype.ext (((P.lift Z C _ _ F.linear G.linear).choose_spec.1.2 _ x.2).1)
@[simp] theorem eval_pair_snd (P : Product (h:=h) R X Y) (F : Coded C A) (G : Coded C B) (x : C.toAdditive.Element) :
    (snd P B).eval ((pair P F G).eval x)=G.eval x :=
  Subtype.ext (((P.lift Z C _ _ F.linear G.linear).choose_spec.1.2 _ x.2).2)
theorem prod_ext (P : Product (h:=h) R X Y) (A : RightModule h R X) (B : RightModule h R Y) {x y : P.module.toAdditive.Element}
    (eq₁ : (fst P A).eval x=(fst P A).eval y) (eq₂ : (snd P B).eval x=(snd P B).eval y) : x=y :=
  Subtype.ext (P.point_ext x.2 y.2 (congrArg Subtype.val eq₁) (congrArg Subtype.val eq₂))

variable (N : NaturalNumbers h) (ring : RingAxioms h R) {I : M}
local notation "G(" A ")" => DirectSum.module N A ring (I:=I)
abbrev atCoord (A : RightModule h R X) {i : M} (mi : r i I) : Coded G(A) A := ⟨_,DirectSum.projection_linear N ring A mi⟩
abbrev insert (A : RightModule h R X) {i : M} (mi : r i I) : Coded A G(A) := ⟨_,DirectSum.inclusion_linear N ring A mi⟩

theorem coord_ext (A : RightModule h R X) {u v : G(A).toAdditive.Element}
    (eqn : ∀ i, ∀ mi : r i I, (atCoord N ring A mi).eval u=(atCoord N ring A mi).eval v) : u=v := by
  apply Subtype.ext (h.function_ext (DirectSum.func N u.2) (DirectSum.func N v.2) (fun i mi => ?_))
  exact (DirectSum.projection_value N u.2).symm.trans ((congrArg Subtype.val (eqn i mi)).trans (DirectSum.projection_value N v.2))

theorem coord_insert (A : RightModule h R X) {i j : M} (mi : r i I) (mj : r j I) (x : A.toAdditive.Element) :
    (atCoord N ring A mj).eval ((insert N ring A mi).eval x)=if i=j then x else 0 := by
  apply Subtype.ext
  have e := (DirectSum.projection_value N ((insert N ring A mi).eval x).2).trans ((congrArg (h.value · j) (DirectSum.inclusion_value x.2)).trans (DirectSum.single_value (X 1) mj))
  split_ifs with eq <;> simpa only [eq,ite_true,ite_false] using e

def diagonal (F : Coded A B) : Coded G(A) G(B) := ⟨_,DirectSum.map_linear N ring A B F.linear⟩
theorem coord_diagonal (F : Coded A B) {i : M} (mi : r i I) (x : G(A).toAdditive.Element) :
    (atCoord N ring B mi).eval ((diagonal N ring F).eval x)= F.eval ((atCoord N ring A mi).eval x) := by
  apply Subtype.ext
  exact (DirectSum.projection_value N ((diagonal N ring F).eval x).2).trans ((DirectSum.map_entry N x.2 mi).trans (congrArg (h.value F.code) (DirectSum.projection_value N x.2).symm))

def left (S : Shift h I) (A : RightModule h R X) : Coded G(A) G(A) := ⟨_,(DirectSum.Shift.left S).map_linear N ring A⟩
def right (S : Shift h I) (A : RightModule h R X) : Coded G(A) G(A) := ⟨_,(DirectSum.Shift.right S).map_linear N ring A⟩
theorem coord_left (S : Shift h I) (A : RightModule h R X) {i : M} (mi : r i I) (x : G(A).toAdditive.Element) :
    (atCoord N ring A mi).eval ((left N ring S A).eval x)=(atCoord N ring A (S.next_mem i mi)).eval x := by
  apply Subtype.ext
  let L := DirectSum.Shift.left S
  have ev := (DirectSum.projection_value N ((left N ring S A).eval x).2).trans ((congrArg (h.value · i) (L.value N x.2)).trans (L.vector_value (X 1) mi))
  exact ev.trans ((if_pos (show i∈L.active from rfl)).trans (DirectSum.projection_value N x.2).symm)

theorem coord_right (S : Shift h I) (A : RightModule h R X) {i : M} (mi : r i I) (x : G(A).toAdditive.Element) :
    (atCoord N ring A mi).eval ((right N ring S A).eval x)=if i=S.head then 0 else (atCoord N ring A (S.prev_mem i mi)).eval x := by
  apply Subtype.ext
  let T := DirectSum.Shift.right S
  have ev := (DirectSum.projection_value N ((right N ring S A).eval x).2).trans ((congrArg (h.value · i) (T.value N x.2)).trans (T.vector_value (X 1) mi))
  by_cases eq : i=S.head
  · exact ev.trans ((if_neg (show i∉T.active from fun a => a eq)).trans (by simp only [if_pos eq]; rfl))
  · exact ev.trans ((if_pos (show i∈T.active from eq)).trans ((DirectSum.projection_value N x.2).symm.trans (by simp only [if_neg eq]; rfl)))

end Coded
end
end Cotorsion.GBC.InternalModule.CoherentEnd
