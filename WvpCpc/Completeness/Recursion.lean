import WvpCpc.Tower.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.Category.ModuleCat.Basic

namespace Cotorsion

open CategoryTheory Order Function Set
universe u
noncomputable section
variable {S : Type u} [Ring S]

/-- The middle module and epimorphism chosen at a successor stage. -/
structure SuccessorStep (X : ModuleCat.{u} S) where
  middle : ModuleCat.{u} S
  map : middle ⟶ X

namespace SuccessorStep
private structure Column (S : Type u) [Ring S] where
  obj : ModuleCat.{u} S
  lower : (i : Ordinal.{u}) → (Y : ModuleCat.{u} S) → obj ⟶ Y

private def asTarget {X Z : ModuleCat.{u} S} (f : X ⟶ Z) (Y : ModuleCat.{u} S) : X ⟶ Y := by
  classical
  exact if he : Z = Y then f ≫ eqToHom he else 0

@[simp] private theorem asTarget_self {X Y : ModuleCat.{u} S} (f : X ⟶ Y) : asTarget f Y = f := by
  simp [asTarget]

private def Column.map (c : Column S) (i j : Ordinal.{u}) (Y : ModuleCat.{u} S) : c.obj ⟶ Y :=
  if i = j then asTarget (𝟙 c.obj) Y else c.lower i Y

private def Column.families {α : Ordinal.{u}} (P : Iio α → Column S) :
    Submodule S ((i : Iio α) → (P i).obj) where
  carrier := {x | ∀ (i j : Iio α), i.val ≤ j.val → (P j).map i.val j.val (P i).obj (x j) = x i}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy i j hij => (map_add _ _ _).trans (congrArg₂ (·+·) (hx i j hij) (hy i j hij))
  smul_mem' := fun r _ hx i j hij => (map_smul _ _ _).trans (congrArg (r • ·) (hx i j hij))

private def Column.eval {α : Ordinal.{u}} (P : Iio α → Column S) (i : Iio α) :
    Shrink.{u} (families P) →ₗ[S] (P i).obj :=
  ((LinearMap.proj i).comp (families P).subtype).comp (Shrink.linearEquiv _ S).toLinearMap

private def limitColumn (α : Ordinal.{u}) (P : Iio α → Column S) : Column S where
  obj := ModuleCat.of S (Shrink.{u} (Column.families P))
  lower i Y := if hi : i < α then asTarget (ModuleCat.ofHom (Column.eval P ⟨i,hi⟩)) Y else 0

variable (E : ∀ X : ModuleCat.{u} S, SuccessorStep X) (M : ModuleCat.{u} S)

private def initialColumn : Column S := ⟨M,fun _ _ => 0⟩

private def successorColumn (α : Ordinal.{u}) (c : Column S) : Column S where
  obj := (E c.obj).middle
  lower i Y := (E c.obj).map ≫ c.map i α Y

private def recipe (α : Ordinal.{u}) : (Iio α → Column S) → Column S :=
  Ordinal.limitRecOn (C := fun α => (Iio α → Column S) → Column S) α
    (fun _ => initialColumn M)
    (fun a _ p => successorColumn E a (p ⟨a,lt_succ a⟩))
    (fun a _ _ p => limitColumn a p)

private def col (α : Ordinal.{u}) : Column S :=
  wellFounded_lt.fix (C := fun _ : Ordinal.{u} => Column S) (fun i prev => recipe E M i (fun j => prev j.val j.prop)) α

private theorem col_eq (α : Ordinal.{u}) : col E M α = recipe E M α (fun j => col E M j.val) :=
  WellFounded.fix_eq _ _ _

private theorem zeroCol : col E M 0 = initialColumn M := by
  rw [col_eq,recipe,Ordinal.limitRecOn_zero]

private theorem succCol (α : Ordinal.{u}) : col E M (succ α) = successorColumn E α (col E M α) := by
  rw [col_eq,recipe,Ordinal.limitRecOn_succ]

private theorem limCol {α : Ordinal.{u}} (hl : IsSuccLimit α) :
    col E M α = limitColumn α (fun i => col E M i.val) := by
  rw [col_eq,recipe,Ordinal.limitRecOn_limit _ _ _ _ hl]

/-- Modules obtained by the successor rule and inverse limits at nonzero limit ordinals. -/
def stage (α : Ordinal.{u}) := (col E M α).obj

theorem stage_zero : stage E M 0 = M := congrArg Column.obj (zeroCol E M)

theorem stage_succ (α : Ordinal.{u}) : stage E M (succ α) = (E (stage E M α)).middle := congrArg Column.obj (succCol E M α)

private def bond (i j : Ordinal.{u}) : stage E M j ⟶ stage E M i :=
  (col E M j).map i j (stage E M i)

@[simp] private theorem bond_self (i : Ordinal.{u}) : bond E M i i = 𝟙 _ := by simp [bond,Column.map,stage]

private theorem lower_of_eq {a b : Column S} (he : a = b) (i : Ordinal.{u}) (Y : ModuleCat.{u} S) :
    a.lower i Y = eqToHom (congrArg Column.obj he) ≫ b.lower i Y := by subst b; simp

private theorem bond_succ {i j : Ordinal.{u}} (hj : i ≤ j) :
    bond E M i (succ j) = eqToHom (stage_succ E M j) ≫ (E (stage E M j)).map ≫ bond E M i j := by
  rw [bond,Column.map,if_neg (hj.trans_lt (lt_succ j)).ne,lower_of_eq (succCol E M j)]
  rfl

private theorem bond_lim {i lam : Ordinal.{u}} (hi : i < lam) (hl : IsSuccLimit lam) :
    bond E M i lam = eqToHom (congrArg Column.obj (limCol E M hl)) ≫
      ModuleCat.ofHom (Column.eval (fun j : Iio lam => col E M j.val) ⟨i,hi⟩) := by
  rw [bond,Column.map,if_neg hi.ne,lower_of_eq (limCol E M hl)]
  simp only [limitColumn,dif_pos hi,asTarget_self,stage]

private theorem bond_comp {i j k : Ordinal.{u}} (h : i ≤ j) (g : j ≤ k) :
    bond E M j k ≫ bond E M i j = bond E M i k := by
  induction k using Ordinal.limitRecOn generalizing i j with
  | H₁ =>
    obtain rfl := Ordinal.le_zero.mp g
    simp
  | H₂ k ih =>
    rcases lt_or_eq_of_le g with g | rfl
    · have hj := Order.lt_succ_iff.mp g
      rw [bond_succ E M hj,bond_succ E M (h.trans hj),Category.assoc,Category.assoc,ih h hj]
    · simp
  | H₃ k hk ih =>
    rcases lt_or_eq_of_le g with g | rfl
    · rw [bond_lim E M g hk,bond_lim E M (h.trans_lt g) hk,Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      ext z
      exact (Shrink.linearEquiv _ S z).2 ⟨i,h.trans_lt g⟩ ⟨j,g⟩ h
    · simp

/-- The transfinite inverse system with the prescribed successor maps. -/
def tower : InverseSystem S (fun α => ↥(stage E M α)) where
  map _ := (bond E M _ _).hom
  map_self i := by change (bond E M i i).hom = LinearMap.id; rw [bond_self]; rfl
  map_comp h g := congrArg ModuleCat.Hom.hom (bond_comp E M h g)

/-- The map after α is the chosen morphism, transported along the identification of the middle module. -/
theorem tower_succ (i : Ordinal.{u}) : ModuleCat.ofHom ((tower E M).map (le_succ i)) =
    eqToHom (stage_succ E M i) ≫ (E (stage E M i)).map := by
  change bond E M i (succ i) = _
  rw [bond_succ E M (le_refl i),bond_self,Category.comp_id]

theorem tower_continuous {lam : Ordinal.{u}} (hl : IsSuccLimit lam) :
    Function.Bijective ((tower E M).toLimit lam) := by
  let P (i : Iio lam) := col E M i.val
  let e := eqToIso (congrArg Column.obj (limCol E M hl))
  let t : stage E M lam ≃ₗ[S] (Column.families P) :=
    e.toLinearEquiv.trans (Shrink.linearEquiv _ S)
  have ht (x : stage E M lam) (i : Iio lam) : (((tower E M).toLimit lam x).val i) = (t x).val i := by
    change bond E M i.val lam x = _
    rw [bond_lim E M i.prop hl]; rfl
  constructor
  · intro x y he
    apply t.injective
    exact Subtype.ext (funext fun i => (ht x i).symm.trans ((congrArg (fun z : (tower E M).limit lam => z.val i) he).trans (ht y i)))
  · intro z
    let v : Column.families P := ⟨z.val,fun i j hij => z.prop i j hij⟩
    refine ⟨t.symm v,Subtype.ext (funext fun i => ?_)⟩
    exact (ht _ i).trans (congrArg (fun a : Column.families P => a.val i) (t.apply_symm_apply v))

end SuccessorStep
end
end Cotorsion
