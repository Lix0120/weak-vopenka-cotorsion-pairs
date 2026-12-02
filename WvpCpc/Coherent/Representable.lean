import WvpCpc.Generic.Modules

namespace Cotorsion.Coherent
open CategoryTheory Opposite OneRing Generic Cardinal
universe u
variable {C : Type u} [SmallCategory C]
noncomputable section

def representable (H : C) : Cᵒᵖ ⥤ Type u := yoneda.obj H

def toRegular (H : C) : Realization (representable H) →ₗ[(algebra C)ᵐᵒᵖ] (algebra C)ᵐᵒᵖ :=
  ofBasis (fun v => arr (show v.1 ⟶ H from v.2)) fun a v => by
    rcases v with ⟨c,f⟩
    by_cases h : a.tgt = c
    · subst c
      simpa only [dif_pos rfl,eqToHom_refl,Category.comp_id] using arr_mul a.hom f
    · simpa only [dif_neg h] using arr_mul_zero a.hom f h

def fromRegular (H : C) : (algebra C)ᵐᵒᵖ →ₗ[(algebra C)ᵐᵒᵖ] Realization (representable H) where
  toFun r := r • (delta (⟨H,𝟙 H⟩ : Keys (representable H)) : Realization (representable H))
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

theorem regular_split (H : C) : (fromRegular H).comp (toRegular H) = LinearMap.id := by
  apply realization_ext
  rintro ⟨c,f⟩
  change fromRegular H (ofBasis _ _ (delta _)) = delta _
  rw [ofBasis_delta]
  change arr f • (delta ⟨H,𝟙 H⟩ : Realization (representable H)) = _
  rw [arr_delta (P := representable H) f (𝟙 H)]
  change delta (⟨c,f ≫ 𝟙 H⟩ : Keys (representable H)) = _
  rw [Category.comp_id]

variable {κ : Cardinal.{u}}

private def emptyGraph (κ : Cardinal.{u}) : SmallGraph κ := ⟨∅,∅⟩
def empty (κ : Cardinal.{u}) := toSkeleton (emptyGraph κ)

private theorem empty_hom_ext {B : SmallGraph κ} (a b : emptyGraph κ ⟶ B) : a = b :=
  SmallGraph.Hom.ext (fun v => False.elim v.prop)

theorem empty_hom (B : Graphs κ) : Nonempty (empty κ ⟶ B) := by
  let f : emptyGraph κ ⟶ (fromSkeleton _).obj B :=
    ⟨⟨fun v => False.elim v.prop,fun {x _} _ => False.elim x.prop⟩,fun {x _} _ => False.elim x.prop⟩
  exact ⟨(fromSkeleton _).preimage ((preCounitIso _).hom ≫ f)⟩

instance (B : Graphs κ) : Subsingleton (empty κ ⟶ B) where
  allEq _ _ := (fromSkeleton _).map_injective ((cancel_epi (preCounitIso _).inv).mp (empty_hom_ext _ _))

theorem ker_aug_subsingleton {B : Type u} [Subsingleton B] (b : B) :
    ∀ x : LinearMap.ker (Augmentation.aug B), x = 0 := by
  have reconstruct (v : Vector B) : Finsupp.single b (Augmentation.aug B v) = v := by
    induction v using vector_induction with
    | hz => simp
    | ha x y hx hy => rw [map_add,Finsupp.single_add,hx,hy]
    | hs x => cases Subsingleton.elim x b; simp [delta]
  intro x
  apply Subtype.ext
  rw [← reconstruct x.val,show Augmentation.aug B x.val = 0 from x.prop,Finsupp.single_zero]
  rfl

theorem at_empty_zero (H : Graphs κ) (t : corner (kerAug (representable H)) (empty κ)) : t = 0 := by
  let P := representable H
  letI : Subsingleton (P.obj (op (empty κ))) := inferInstanceAs (Subsingleton (empty κ ⟶ H))
  apply (kernelComponent P (empty κ)).injective
  rw [map_zero]
  exact ker_aug_subsingleton (B := P.obj (op (empty κ))) (empty_hom H).some _

theorem zero_restriction (H C' : Graphs κ) (a : empty κ ⟶ C') (x : kerAug (representable H)) :
    arr a • x = 0 := by
  let t : corner (kerAug (representable H)) (empty κ) :=
    ⟨arr a • x,by change arr (𝟙 _) • (arr a • x) = _; rw [← mul_smul,arr_mul,Category.id_comp]⟩
  exact congrArg Subtype.val (at_empty_zero H t)

theorem point_restriction {i j : C} (a : i ⟶ j) (x : Realization (point C)) :
    (arr a • x) ⟨i,PUnit.unit⟩ = x ⟨j,PUnit.unit⟩ := by
  classical
  induction x using vector_induction with
  | hz => simp
  | ha x y hx hy => simp [smul_add,Finsupp.add_apply,hx,hy]
  | hs v =>
    rcases v with ⟨c,b⟩
    cases b
    by_cases h : j = c
    · subst c
      rw [arr_delta (P := point C) a PUnit.unit]
      simp [delta,point]
    · have z := corner_smul_wrong (Realization (point C)) a (cornerDelta (P := point C) c PUnit.unit) h
      change arr a • (delta _ : Realization (point C)) = 0 at z
      rw [z]
      simp only [Finsupp.zero_apply,delta,Finsupp.single_apply]
      split_ifs with he
      · exact (h (congrArg Sigma.fst he).symm).elim
      · rfl

theorem representable_hom_zero (H : Graphs κ) (f : kerAug (representable H) ⟶ ModuleOf (point (Graphs κ))) :
    f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  rintro ⟨i,b⟩
  cases b
  let a := (empty_hom i).some
  rw [← point_restriction a (f x),← f.hom.map_smul,zero_restriction,map_zero]
  rfl

end
end Cotorsion.Coherent
