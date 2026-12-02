import WvpCpc.OneRing.Corners
import WvpCpc.Precover.Subadditive

namespace Cotorsion.Generic
open CategoryTheory Opposite OneRing Classical
universe u
variable {C : Type u} [SmallCategory C] {D : Type u} [SemilatticeSup D]

/-- Evaluation of a presheaf on a directed family of injective inclusions. -/
structure Presentation (P : Cᵒᵖ ⥤ Type u) (D : Type u) [SemilatticeSup D] where
  rep : D → C
  inc (i : D) : P.obj (op (rep i))
  transition {i j : D} : i ≤ j → (rep i ⟶ rep j)
  trans_id (i : D) : transition (le_refl i) = 𝟙 (rep i)
  trans_comp {i j k : D} (h : i ≤ j) (g : j ≤ k) : transition h ≫ transition g = transition (h.trans g)
  res_inc {i j : D} (h : i ≤ j) : P.map (transition h).op (inc j) = inc i
  factor {c : C} (x : P.obj (op c)) : ∃ (i : D) (a : c ⟶ rep i), P.map a.op (inc i) = x
  unique_factor {c : C} {i : D} {a b : c ⟶ rep i} :
    P.map a.op (inc i) = P.map b.op (inc i) → a = b

namespace Presentation
variable {P : Cᵒᵖ ⥤ Type u} (F : Presentation P D)
variable (X : Type u) [AddCommGroup X] [Module (algebra C)ᵐᵒᵖ X]

noncomputable def system : InverseSets D where
  obj s := corner X (F.rep s)
  res h := cornerPull X (F.transition h)
  res_self s v := by dsimp; rw [F.trans_id,cornerPull_self]
  res_comp h g v := by dsimp; rw [cornerPull_comp,F.trans_comp]

noncomputable def inclusion (s : D) : Realization P := delta ⟨F.rep s,F.inc s⟩

theorem restrict_inclusion {i j : D} (h : i ≤ j) : arr (F.transition h) • F.inclusion j = F.inclusion i := by
  rw [inclusion,arr_delta,F.res_inc]; rfl

theorem fixed_inclusion (i : D) : arr (𝟙 (F.rep i)) • F.inclusion i = F.inclusion i := by
  simpa [F.trans_id] using F.restrict_inclusion (le_refl i)

noncomputable def evaluate (f : Realization P →ₗ[(algebra C)ᵐᵒᵖ] X) : (F.system X).Sections :=
  ⟨fun i => ⟨f (F.inclusion i),by change arr _ • f _ = _; rw [← f.map_smul,F.fixed_inclusion]⟩,
    fun _ _ h => Subtype.ext (by change arr _ • f _ = _; rw [← f.map_smul,F.restrict_inclusion])⟩

variable {X}
theorem factor_eq {c : C} {i j : D} (a : c ⟶ F.rep i) (b : c ⟶ F.rep j)
    (h : P.map a.op (F.inc i) = P.map b.op (F.inc j)) :
    a ≫ F.transition (le_sup_left : i ≤ i ⊔ j) = b ≫ F.transition le_sup_right := by
  apply F.unique_factor
  simpa [op_comp,FunctorToTypes.map_comp_apply,F.res_inc] using h

noncomputable def assign (z : (F.system X).Sections) (v : Keys P) : X :=
  arr (F.factor v.2).choose_spec.choose • (z.val (F.factor v.2).choose).val

theorem assign_factor (z : (F.system X).Sections) {c : C} {i : D} (a : c ⟶ F.rep i) :
    F.assign z ⟨c,P.map a.op (F.inc i)⟩ = arr a • (z.val i).val := by
  let v := P.map a.op (F.inc i)
  let j := (F.factor v).choose
  let b := (F.factor v).choose_spec.choose
  have hb : P.map b.op (F.inc j) = v := (F.factor v).choose_spec.choose_spec
  have h := F.factor_eq b a hb
  have compat {l m : D} (hl : l ≤ m) : arr (F.transition hl) • (z.val m).val = (z.val l).val :=
    congrArg Subtype.val (z.prop l m hl)
  change arr b • (z.val j).val = _
  calc arr b • (z.val j).val = arr (b ≫ F.transition (le_sup_left : j ≤ j ⊔ i)) • (z.val (j ⊔ i)).val := by
         rw [← arr_mul,mul_smul,compat]
       _ = arr (a ≫ F.transition le_sup_right) • (z.val (j ⊔ i)).val := congrArg (fun d => arr d • (z.val (j ⊔ i)).val) h
       _ = arr a • (z.val i).val := by rw [← arr_mul,mul_smul,compat]

noncomputable def fromSection (z : (F.system X).Sections) : Realization P →ₗ[(algebra C)ᵐᵒᵖ] X :=
  ofBasis (F.assign z) fun a v => by
    obtain ⟨A,B,a⟩ := a
    obtain ⟨V,v⟩ := v
    obtain ⟨i,b,rfl⟩ := F.factor v
    by_cases h : B = V
    · subst V
      simp only [dif_pos rfl,eqToHom_refl,Category.comp_id]
      change arr a • F.assign z ⟨B,P.map b.op (F.inc i)⟩ = _
      rw [F.assign_factor,← mul_smul,arr_mul]
      have he : P.map a.op (P.map b.op (F.inc i)) = P.map (a ≫ b).op (F.inc i) := by simp
      rw [he,F.assign_factor]
      simp
    · rw [dif_neg h]
      change arr a • F.assign z ⟨V,P.map b.op (F.inc i)⟩ = 0
      rw [F.assign_factor,← mul_smul,arr_mul_zero _ _ h,zero_smul]

theorem fromSection_inclusion (z : (F.system X).Sections) (i : D) : F.fromSection z (F.inclusion i) = (z.val i).val := by
  unfold fromSection inclusion
  rw [ofBasis_delta]
  have he := F.assign_factor z (𝟙 (F.rep i))
  simpa using he.trans (z.val i).prop

theorem ext_inclusion {f g : Realization P →ₗ[(algebra C)ᵐᵒᵖ] X}
    (h : ∀ i, f (F.inclusion i) = g (F.inclusion i)) : f = g := by
  apply realization_ext
  rintro ⟨c,v⟩
  obtain ⟨i,a,rfl⟩ := F.factor v
  rw [← arr_delta]
  exact (f.map_smul (arr a) (F.inclusion i)).trans ((congrArg (fun x : X => arr a • x) (h i)).trans (g.map_smul _ _).symm)

end Presentation
end Cotorsion.Generic
