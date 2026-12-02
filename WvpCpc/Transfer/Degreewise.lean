import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

namespace Cotorsion.Transfer

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

noncomputable instance : Abelian (ShortComplex C) := by
  have comp_iso {X Y : ShortComplex C} (f : X ⟶ Y) (p : ShortComplex C ⥤ C)
      [p.PreservesZeroMorphisms] [PreservesFiniteLimits p] [PreservesFiniteColimits p] :
      IsIso (p.map (Abelian.coimageImageComparison f)) := by
    let e := Abelian.PreservesCoimageImageComparison.iso p f
    rw [Arrow.isIso_iff_isIso_of_isIso e.hom]
    infer_instance
  have : ∀ {X Y : ShortComplex C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    exact @ShortComplex.isIso_of_isIso _ _ _ _ _ (Abelian.coimageImageComparison f)
      (comp_iso f ShortComplex.π₁) (comp_iso f ShortComplex.π₂) (comp_iso f ShortComplex.π₃)
  exact Abelian.ofCoimageImageComparisonIsIso

/-- Short exactness of short complexes is degreewise. -/
theorem shortExact_iff_degreewise (S : ShortComplex (ShortComplex C)) :
    S.ShortExact ↔ (S.map ShortComplex.π₁).ShortExact ∧
      (S.map ShortComplex.π₂).ShortExact ∧ (S.map ShortComplex.π₃).ShortExact := by
  constructor
  · intro h
    exact ⟨h.map_of_exact _, h.map_of_exact _, h.map_of_exact _⟩
  · rintro ⟨h₁, h₂, h₃⟩
    haveI : Mono S.f.τ₁ := h₁.mono_f
    haveI : Mono S.f.τ₂ := h₂.mono_f
    haveI : Mono S.f.τ₃ := h₃.mono_f
    haveI : Epi S.g.τ₁ := h₁.epi_g
    haveI : Epi S.g.τ₂ := h₂.epi_g
    haveI : Epi S.g.τ₃ := h₃.epi_g
    haveI : Mono S.f := ⟨fun a b hab => ShortComplex.hom_ext _ _
      ((cancel_mono S.f.τ₁).mp (congrArg ShortComplex.Hom.τ₁ hab))
      ((cancel_mono S.f.τ₂).mp (congrArg ShortComplex.Hom.τ₂ hab))
      ((cancel_mono S.f.τ₃).mp (congrArg ShortComplex.Hom.τ₃ hab))⟩
    haveI : Epi S.g := ⟨fun a b hab => ShortComplex.hom_ext _ _
      ((cancel_epi S.g.τ₁).mp (congrArg ShortComplex.Hom.τ₁ hab))
      ((cancel_epi S.g.τ₂).mp (congrArg ShortComplex.Hom.τ₂ hab))
      ((cancel_epi S.g.τ₃).mp (congrArg ShortComplex.Hom.τ₃ hab))⟩
    refine ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' S.f S.zero ?_)) inferInstance inferInstance
    haveI := h₁.mono_f
    haveI := h₂.mono_f
    haveI := h₃.mono_f
    intro T k hk
    let t₁ := h₁.exact.lift k.τ₁ (congrArg ShortComplex.Hom.τ₁ hk)
    let t₂ := h₂.exact.lift k.τ₂ (congrArg ShortComplex.Hom.τ₂ hk)
    let t₃ := h₃.exact.lift k.τ₃ (congrArg ShortComplex.Hom.τ₃ hk)
    have e₁ : t₁ ≫ S.f.τ₁ = k.τ₁ := h₁.exact.lift_f _ _
    have e₂ : t₂ ≫ S.f.τ₂ = k.τ₂ := h₂.exact.lift_f _ _
    have e₃ : t₃ ≫ S.f.τ₃ = k.τ₃ := h₃.exact.lift_f _ _
    refine ⟨ShortComplex.homMk t₁ t₂ t₃ ?_ ?_, ShortComplex.hom_ext _ _ e₁ e₂ e₃⟩
    · apply (cancel_mono S.f.τ₂).mp
      rw [assoc, ← S.f.comm₁₂, ← assoc, e₁, assoc, e₂, k.comm₁₂]
    · apply (cancel_mono S.f.τ₃).mp
      rw [assoc, ← S.f.comm₂₃, ← assoc, e₂, assoc, e₃, k.comm₂₃]

end Cotorsion.Transfer
