import WvpCpc.OneRing.Corners
import WvpCpc.OneRing.GraphModules
import WvpCpc.Precover.Augmentation

namespace Cotorsion.OneRing
open CategoryTheory Opposite Classical
universe u
variable {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u)
noncomputable def componentIn (c : C) : Vector (P.obj (op c)) →ₗ[k] Realization P :=
  Finsupp.linearCombination k (fun x => delta ⟨c,x⟩)

noncomputable def componentOut (c : C) : Realization P →ₗ[k] Vector (P.obj (op c)) :=
  Finsupp.linearCombination k (fun v : Keys P => if h : v.1 = c then delta (P.map (eqToHom h.symm).op v.2) else 0)

@[simp] theorem componentIn_delta (c : C) (x : P.obj (op c)) :
    componentIn P c (delta x) = delta ⟨c,x⟩ := by simp [componentIn,delta]

@[simp] theorem componentOut_delta (c : C) (v : Keys P) :
    componentOut P c (delta v) =
      if h : v.1 = c then delta (P.map (eqToHom h.symm).op v.2) else 0 := by simp [componentOut,delta]

@[simp] theorem out_in (c : C) (x : Vector (P.obj (op c))) :
    componentOut P c (componentIn P c x) = x := by
  have he : (componentOut P c).comp (componentIn P c) = LinearMap.id := linear_ext fun _ => by simp
  exact LinearMap.congr_fun he x

theorem in_out (c : C) (x : Realization P) : componentIn P c (componentOut P c x) = arr (𝟙 c) • x := by
  induction x using vector_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,smul_add,hx,hy]
  | hs v =>
    rcases v with ⟨i,v⟩
    by_cases h : i = c
    · subst c; rw [arr_delta]; simp
    · rw [arr,element_smul,pull_delta]
      simp [pullBasis,h,Ne.symm h]

theorem in_injective (c : C) : Function.Injective (componentIn P c) :=
  fun _ _ he => by simpa using congrArg (componentOut P c) he

theorem arr_componentIn {c d : C} (a : c ⟶ d) (x : Vector (P.obj (op d))) :
    arr a • componentIn P d x =
      componentIn P c (Finsupp.lmapDomain k k (P.map a.op) x) := by
  induction x using vector_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,smul_add,hx,hy]
  | hs b => rw [componentIn_delta,arr_delta]; simp [delta,componentIn]

theorem corner_out (c : C) (x : corner (Realization P) c) : componentIn P c (componentOut P c x.val) = x.val :=
  (in_out P c x.val).trans x.prop

variable {κ : Cardinal.{u}}
namespace GraphTower
variable (T : GraphTower κ) (i : Ordinal.{u})

theorem augmentation_component (c : Graphs κ) (x : Vector ((T.family i).obj (op c))) :
    T.ε i (componentIn (T.family i) c x) =
      (Finsupp.single ⟨c,PUnit.unit⟩ (Augmentation.aug _ x) : Realization (onePoint κ)) := by
  induction x using vector_induction with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,Finsupp.single_add]
  | hs b =>
    rw [componentIn_delta]
    change realizeMap toPoint (delta _) = _
    rw [realizeMap_delta]
    simp [delta,toPoint]

noncomputable def kernelComponent (c : Graphs κ) :
    corner (T.K i) c ≃+ LinearMap.ker (Augmentation.aug ((T.family i).obj (op c))) where
  toFun x := ⟨componentOut (T.family i) c x.val.val,by
    have he := T.augmentation_component i c (componentOut (T.family i) c x.val.val)
    rw [in_out] at he
    have fixed := congrArg Subtype.val x.prop
    change arr (𝟙 c) • x.val.val = x.val.val at fixed
    rw [fixed,x.val.prop] at he
    exact Finsupp.single_eq_zero.mp he.symm⟩
  invFun x := ⟨⟨componentIn (T.family i) c x.val,by
    change T.ε i _ = 0
    rw [T.augmentation_component,x.prop,Finsupp.single_zero]⟩,by
    apply Subtype.ext
    change arr (𝟙 c) • componentIn _ _ _ = _
    rw [← in_out,out_in]⟩
  left_inv x := Subtype.ext (Subtype.ext ((in_out _ _ _).trans (congrArg Subtype.val x.prop)))
  right_inv x := Subtype.ext (out_in _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem kernelComponent_res {c d : Graphs κ} (a : c ⟶ d) (x : corner (T.K i) d) :
    (T.kernelComponent i c (cornerPull (T.K i) a x)).val =
      Finsupp.lmapDomain k k ((T.family i).map a.op) (T.kernelComponent i d x).val := by
  change componentOut _ c (arr a • x.val.val) = _
  have he : componentIn (T.family i) d (componentOut _ d x.val.val) = x.val.val :=
    (in_out _ _ _).trans (congrArg Subtype.val x.prop)
  rw [← he,arr_componentIn,out_in]
  rfl

end GraphTower
end Cotorsion.OneRing
