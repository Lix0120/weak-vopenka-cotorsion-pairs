import WvpCpc.Generic.Modules
import WvpCpc.Precover

namespace Cotorsion.Generic
open CategoryTheory Cardinal Limits
universe u

/-- The cardinal contradiction in the proofs of Theorems 2.1 and 3.1. -/
theorem no_precover_of_cardinal {R : Type u} [Ring R] {N : ModuleCat.{u} R}
    (M E K : Ordinal.{u} → ModuleCat.{u} R)
    (ι : ∀ i, M i ⟶ E i) (ε : ∀ i, E i ⟶ N)
    (hι : ∀ i, Function.Injective (ι i))
    (he : ∀ i, ∃ (l : K i ⟶ E i) (w : l ≫ ε i = 0), (ShortComplex.mk l (ε i) w).ShortExact)
    (orth : ∀ i j, ExtOrth (M j) (K i)) (zero : ∀ i (f : M i ⟶ K i), f = 0)
    (large : ∀ c : Cardinal.{u}, ∃ i, c < #(M i)) :
    ¬ ∀ (A B : ModuleCat.{u} R → Prop), IsCotorsionPair A B →
      ∃ (P : ModuleCat.{u} R) (p : P ⟶ N), IsPrecover A p := by
  intro hp
  let D (Y : ModuleCat.{u} R) := ∃ i, Y = K i
  let A (X : ModuleCat.{u} R) := ∀ Y, D Y → ExtOrth X Y
  obtain ⟨P,p,hP,liftP⟩ := hp A _ (leftOrthogonal_pair D)
  obtain ⟨i,hi⟩ := large #P
  obtain ⟨l,w,h⟩ := he i
  have hM : A (M i) := by rintro _ ⟨j,rfl⟩; exact orth j i
  obtain ⟨a,ha⟩ := liftP _ hM (ι i ≫ ε i)
  obtain ⟨b,hb⟩ := ExtOrth.lift (hP _ ⟨i,rfl⟩) l _ w h p
  let d := a ≫ b - ι i
  have hd : d ≫ ε i = 0 := by simp [d,Category.assoc,hb,ha]
  letI : Mono (ShortComplex.mk l (ε i) w).f := h.mono_f
  let f := h.exact.lift d hd
  have hz : d = 0 := by
    calc d = f ≫ l := (h.exact.lift_f d hd).symm
         _ = 0 := by rw [zero i f,zero_comp]
  have hinj : Function.Injective a := by
    intro x y eq
    apply hι i
    have hi' : a ≫ b = ι i := sub_eq_zero.mp hz
    rw [← hi']
    exact congrArg b eq
  exact (not_le_of_gt hi) (Cardinal.mk_le_of_injective hinj)

noncomputable def kerι {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u) :
    kerAug P ⟶ ModuleOf P := ModuleCat.ofHom (LinearMap.ker (aug P).hom).subtype

theorem augmentation_shortExact {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u)
    (hp : ∀ c, Nonempty (P.obj c)) : ∃ (l : kerAug P ⟶ ModuleOf P) (w : l ≫ aug P = 0),
      (ShortComplex.mk l (aug P) w).ShortExact := by
  have h : kerι P ≫ aug P = 0 := by ext x; exact x.prop
  refine ⟨_,h,ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact Submodule.range_subtype _
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (aug_surjective _ hp)

end Cotorsion.Generic
