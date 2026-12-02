import WvpCpc.Generic.RelTower
import WvpCpc.Generic.CollapseName
import WvpCpc.OneRing.ModuleMaps
import WvpCpc.OneRing.Stages

namespace Cotorsion.Generic
open CategoryTheory Cardinal Set Function Opposite
universe u
noncomputable section
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}}

abbrev Inj (X Y : RelStructure.{u} arity) := {f : X ⟶ Y // Injective f.toFun}

def injComp {X Y Z : RelStructure.{u} arity} (f : Inj X Y) (g : Inj Y Z) : Inj X Z :=
  ⟨f.val ≫ g.val,g.prop.comp f.prop⟩

theorem iso_injective {X Y : RelStructure.{u} arity} (e : X ≅ Y) : Injective e.hom.toFun := by
  intro x y h
  have eqn (z : X.Carrier) : e.inv.toFun (e.hom.toFun z) = z :=
    congrArg (fun f : X ⟶ X => f.toFun z) e.hom_inv_id
  exact (eqn _).symm.trans ((congrArg e.inv.toFun h).trans (eqn _))

namespace Tower
variable (T : Tower arity κ)

abbrev Admissible := {A : SmallStructure arity κ // ∃ j, Nonempty (Inj A.obj (T.obj j))}

instance : SmallCategory T.Admissible where
  Hom A B := Inj A.val.obj B.val.obj
  id _ := ⟨𝟙 _,injective_id⟩
  comp f g := injComp f g

def inclusion : T.Admissible ⥤ RelStructure.{u} arity where
  obj A := A.val.obj
  map f := f.val

abbrev C := Skeleton T.Admissible

def structures : T.C ⥤ RelStructure.{u} arity := fromSkeleton _ ⋙ T.inclusion

def arrow {A B : T.C} (f : A ⟶ B) : Inj (T.structures.obj A) (T.structures.obj B) :=
  ⟨T.structures.map f,((fromSkeleton _).map f : Inj _ _).prop⟩

def arrowOf {A B : T.C} (f : Inj (T.structures.obj A) (T.structures.obj B)) : A ⟶ B :=
  (fromSkeleton _).preimage f

@[simp] theorem arrow_arrowOf {A B : T.C} (f : Inj (T.structures.obj A) (T.structures.obj B)) :
    T.arrow (T.arrowOf f) = f := by
  apply Subtype.ext
  change T.inclusion.map ((fromSkeleton _).map ((fromSkeleton _).preimage f)) = _
  rw [Functor.map_preimage]
  rfl

@[simp] theorem arrow_id (A : T.C) : (T.arrow (𝟙 A)).val = 𝟙 _ := T.structures.map_id A
@[simp] theorem arrow_comp {A B C : T.C} (a : A ⟶ B) (b : B ⟶ C) :
    (T.arrow (a ≫ b)).val = (T.arrow a).val ≫ (T.arrow b).val := T.structures.map_comp _ _

theorem arrow_ext {A B : T.C} {f g : A ⟶ B} (e : (T.arrow f).val = (T.arrow g).val) : f = g :=
  (fromSkeleton _).map_injective (Subtype.ext e)

theorem card_obj (A : T.C) : #(T.structures.obj A).Carrier ≤ κ := by
  change #((fromSkeleton _).obj A).val.vertices ≤ κ
  exact (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_out _)

theorem admissible (A : T.C) : ∃ j, Nonempty (Inj (T.structures.obj A) (T.obj j)) :=
  ((fromSkeleton _).obj A).prop

def incl {X : RelStructure.{u} arity} (s : Set X.Carrier) : Inj (X.induced s) X :=
  ⟨⟨Subtype.val,fun _ _ h => h⟩,Subtype.val_injective⟩

theorem rep_exists (j : Ordinal.{u}) (s : OneRing.SmallSets κ (T.obj j).Carrier) :
    ∃ A : T.C, Nonempty (T.structures.obj A ≅ (T.obj j).induced s.val) := by
  obtain ⟨B,⟨e⟩⟩ := small_iso ((T.obj j).induced s.val) κ s.prop
  let b : T.Admissible := ⟨B,j,⟨injComp ⟨e.hom,iso_injective e⟩ (incl _)⟩⟩
  exact ⟨toSkeleton b,⟨T.inclusion.mapIso (preCounitIso b) ≪≫ e⟩⟩

def injections (X : RelStructure.{u} arity) : T.Cᵒᵖ ⥤ Type u where
  obj A := Inj (T.structures.obj A.unop) X
  map a x := injComp (T.arrow a.unop) x
  map_id _ := funext fun x => Subtype.ext (by simp [injComp])
  map_comp _ _ := funext fun x => Subtype.ext (by simp [injComp])

abbrev Prior (i : Ordinal.{u}) := Shrink.{u} (Iio i)

def prior {i : Ordinal.{u}} (l : Prior i) : Iio i := (equivShrink _).symm l

abbrev F (i : Ordinal.{u}) (X : RelStructure.{u} arity) := (X ⟶ T.obj i) ⊕ Σ l : Prior i, Inj X (T.obj (prior l).val)

def restrictF {X Y : RelStructure.{u} arity} (a : Inj X Y) {i : Ordinal.{u}} : T.F i Y → T.F i X
  | .inl f => .inl (a.val ≫ f)
  | .inr ⟨l,f⟩ => .inr ⟨l,injComp a f⟩

def family (i : Ordinal.{u}) : T.Cᵒᵖ ⥤ Type u where
  obj A := T.F i (T.structures.obj A.unop)
  map a := T.restrictF (T.arrow a.unop)
  map_id _ := funext fun x => by rcases x with (f|⟨l,f⟩) <;> simp [restrictF,injComp]
  map_comp _ _ := funext fun x => by rcases x with (f|⟨l,f⟩) <;> simp [restrictF,injComp]

theorem eq_of_inj {i j} (f : Inj (T.obj j) (T.obj i)) : i = j :=
  le_antisymm (T.toCounterexample.le_of_hom f.val) (T.mono_card.le_iff_le.mp (mk_le_of_injective f.prop))

theorem unique_F (i j : Ordinal.{u}) : Nonempty (Unique (T.F i (T.obj j))) := by
  classical
  by_cases hij : i ≤ j
  · refine ⟨⟨⟨Sum.inl (T.hom hij)⟩,?_⟩⟩
    rintro (f|⟨l,f⟩)
    · exact congrArg Sum.inl (@Subsingleton.elim _ T.toCounterexample.unique_hom _ _)
    · exact (not_le_of_gt (prior l).prop (hij.trans_eq (T.eq_of_inj f).symm)).elim
  · have hji := lt_of_not_ge hij
    let l : Prior i := equivShrink _ ⟨j,hji⟩
    have hl : (prior l).val = j := congrArg Subtype.val ((equivShrink _).symm_apply_apply _)
    let g : Inj (T.obj j) (T.obj (prior l).val) := hl.symm ▸ (⟨𝟙 _,injective_id⟩ : Inj (T.obj j) (T.obj j))
    refine ⟨⟨⟨Sum.inr ⟨l,g⟩⟩,?_⟩⟩
    rintro (f|⟨b,f⟩)
    · exact (hij (T.toCounterexample.le_of_hom f)).elim
    · have he : b = l := (equivShrink _).symm.injective (Subtype.ext ((T.eq_of_inj f).trans hl.symm))
      subst b
      exact congrArg (fun f => Sum.inr (Sigma.mk l f)) (Subtype.ext (@Subsingleton.elim _ T.toCounterexample.unique_hom _ _))

end Tower
end
end Cotorsion.Generic
