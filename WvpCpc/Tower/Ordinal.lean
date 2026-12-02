import WvpCpc.Tower
import Mathlib.Algebra.Equiv.TransferInstance

namespace Cotorsion.InverseSystem

open Order
universe u v
variable {R : Type v} [Ring R] {A : Ordinal.{u} → Type u}
  [∀ α, AddCommGroup (A α)] [∀ α, Module Rᵐᵒᵖ (A α)]
  (a : InverseSystem Rᵐᵒᵖ A)

/-- Restrict the system to the ordinals at most `δ`. -/
def restrict (δ : Ordinal.{u}) : InverseSystem Rᵐᵒᵖ (fun α : Set.Iic δ => A α.1) where
  map h := a.map h
  map_self α := a.map_self α.1
  map_comp h k := a.map_comp h k

instance small_stage (α : Ordinal.{u}) :
    Small.{u} ((a.restrict α).P (⟨α,le_refl α⟩ : Set.Iic α)) := by
  unfold P
  infer_instance

/-- `P α` has a carrier in the same universe as the modules `A ξ`. -/
noncomputable abbrev ordinalStage (α : Ordinal.{u}) : Type u :=
  Shrink.{u} ((a.restrict α).P (⟨α,le_refl α⟩ : Set.Iic α))

/-- Identifying the stage computed in `[0,α]` with its copy in `[0,δ]`. -/
noncomputable def stageEquiv {δ : Ordinal.{u}} (α : Set.Iic δ) :
    a.ordinalStage α.1 ≃ₗ[Rᵐᵒᵖ] (a.restrict δ).P α :=
  (Shrink.linearEquiv _ Rᵐᵒᵖ).trans
    { toFun := fun z => ⟨(z.1.1, fun ξ => z.1.2 ⟨⟨ξ.1.1,(show ξ.1.1 < α.1 from ξ.2).le⟩,ξ.2⟩),
        fun ξ => z.2 ⟨⟨ξ.1.1,(show ξ.1.1 < α.1 from ξ.2).le⟩,ξ.2⟩⟩
      invFun := fun z => ⟨(z.1.1, fun ξ => z.1.2 ⟨⟨ξ.1.1,(show ξ.1.1 < α.1 from ξ.2).le.trans α.2⟩,ξ.2⟩),
        fun ξ => z.2 ⟨⟨ξ.1.1,(show ξ.1.1 < α.1 from ξ.2).le.trans α.2⟩,ξ.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The restriction map from `P β` to `P α`. -/
noncomputable def ordinalMap {α β : Ordinal.{u}} (h : α ≤ β) :
    a.ordinalStage β →ₗ[Rᵐᵒᵖ] a.ordinalStage α :=
  (a.stageEquiv (⟨α,h⟩ : Set.Iic β)).symm.toLinearMap.comp
    (((a.restrict β).p (show (⟨α,h⟩ : Set.Iic β) ≤ ⟨β,le_refl β⟩ from h)).comp
      (a.stageEquiv (⟨β,le_refl β⟩ : Set.Iic β)).toLinearMap)

/-- Computing a restriction in a bounded interval gives the same restriction map. -/
theorem stageEquiv_map {δ : Ordinal.{u}} {α β : Set.Iic δ} (h : α ≤ β) (x : a.ordinalStage β) :
    a.stageEquiv α (a.ordinalMap h x) = (a.restrict δ).p h (a.stageEquiv β x) := by
  simp only [ordinalMap, LinearMap.comp_apply, LinearEquiv.coe_coe, stageEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  rfl

noncomputable def ordinalTower : InverseSystem Rᵐᵒᵖ a.ordinalStage where
  map := a.ordinalMap
  map_self α := by
    apply LinearMap.ext
    intro x
    apply (a.stageEquiv (⟨α,le_refl α⟩ : Set.Iic α)).injective
    exact a.stageEquiv_map (α := ⟨α,le_refl α⟩) (β := ⟨α,le_refl α⟩) le_rfl x
  map_comp {α β γ} h k := by
    apply LinearMap.ext
    intro x
    apply (a.stageEquiv (⟨α,h.trans k⟩ : Set.Iic γ)).injective
    change a.stageEquiv (⟨α,h.trans k⟩ : Set.Iic γ) (a.ordinalMap h (a.ordinalMap k x)) = _
    rw [a.stageEquiv_map (α := ⟨α,h.trans k⟩) (β := ⟨β,k⟩),
      a.stageEquiv_map (α := ⟨β,k⟩) (β := ⟨γ,le_refl γ⟩),
      a.stageEquiv_map (α := ⟨α,h.trans k⟩) (β := ⟨γ,le_refl γ⟩)]
    rfl

set_option maxHeartbeats 1000000 in
/-- The limit of the class-indexed tower at `δ` agrees with the limit of its restriction. -/
noncomputable def boundedLimitEquiv (δ : Ordinal.{u}) :
    a.ordinalTower.limit δ ≃ₗ[Rᵐᵒᵖ] (a.restrict δ).tower.limit (⟨δ,le_refl δ⟩ : Set.Iic δ) where
  toFun z := ⟨fun α => a.stageEquiv α.1 (z.1 ⟨α.1.1,α.2⟩), fun α β h => by
    exact (a.stageEquiv_map h (z.1 ⟨β.1.1,β.2⟩)).symm.trans
      (congrArg (a.stageEquiv α.1) (z.2 ⟨α.1.1,α.2⟩ ⟨β.1.1,β.2⟩ h))⟩
  invFun z := ⟨fun α => (a.stageEquiv (⟨α.1,(show α.1 < δ from α.2).le⟩ : Set.Iic δ)).symm
    (z.1 ⟨⟨α.1,(show α.1 < δ from α.2).le⟩,α.2⟩), fun α β h => by
      apply (a.stageEquiv (⟨α.1,(show α.1 < δ from α.2).le⟩ : Set.Iic δ)).injective
      change a.stageEquiv _ (a.ordinalMap _ _) = _
      rw [a.stageEquiv_map (α := ⟨α.1,(show α.1 < δ from α.2).le⟩) (β := ⟨β.1,(show β.1 < δ from β.2).le⟩),
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact z.2 ⟨⟨α.1,(show α.1 < δ from α.2).le⟩,α.2⟩ ⟨⟨β.1,(show β.1 < δ from β.2).le⟩,β.2⟩ h⟩
  left_inv z := by
    apply Subtype.ext
    funext α
    exact (a.stageEquiv (⟨α.1,(show α.1 < δ from α.2).le⟩ : Set.Iic δ)).symm_apply_apply (z.1 α)
  right_inv z := by
    apply Subtype.ext
    funext α
    exact (a.stageEquiv α.1).apply_symm_apply (z.1 α)
  map_add' x y := by
    apply Subtype.ext
    funext α
    exact (a.stageEquiv α.1).map_add (x.1 ⟨α.1.1,α.2⟩) (y.1 ⟨α.1.1,α.2⟩)
  map_smul' r x := by
    apply Subtype.ext
    funext α
    exact (a.stageEquiv α.1).map_smul r (x.1 ⟨α.1.1,α.2⟩)

theorem boundedLimitEquiv_toLimit (δ : Ordinal.{u}) (x : a.ordinalStage δ) :
    a.boundedLimitEquiv δ (a.ordinalTower.toLimit δ x) =
      (a.restrict δ).tower.toLimit (⟨δ,le_refl δ⟩ : Set.Iic δ) (a.stageEquiv _ x) := by
  apply Subtype.ext
  funext α
  exact a.stageEquiv_map (α := α.1) (β := ⟨δ,le_refl δ⟩) (show α.1.1 < δ from α.2).le x

instance small_limit {S : Type v} [Ring S] {M : Ordinal.{u} → Type u}
    [∀ α, AddCommGroup (M α)] [∀ α, Module S (M α)] (T : InverseSystem S M) (δ : Ordinal.{u}) :
    Small.{u} (T.limit δ) := by unfold limit; infer_instance

/-- The inverse limit below `δ`, with a carrier in `Type u`. -/
noncomputable abbrev ordinalLimit {S : Type v} [Ring S] {M : Ordinal.{u} → Type u}
    [∀ α, AddCommGroup (M α)] [∀ α, Module S (M α)] (T : InverseSystem S M)
    (δ : Ordinal.{u}) : Type u := Shrink.{u} (T.limit δ)

/-- The canonical map into the inverse limit below `δ`. -/
noncomputable def toOrdinalLimit {S : Type v} [Ring S] {M : Ordinal.{u} → Type u}
    [∀ α, AddCommGroup (M α)] [∀ α, Module S (M α)] (T : InverseSystem S M) (δ : Ordinal.{u}) :
    M δ →ₗ[S] T.ordinalLimit δ :=
  (Shrink.linearEquiv _ S).symm.toLinearMap.comp (T.toLimit δ)

/-- Continuity at every nonzero limit ordinal of the universe. -/
theorem ordinalTower_continuous (δ : Ordinal.{u}) (hl : IsSuccLimit δ) :
    Function.Bijective (a.ordinalTower.toOrdinalLimit δ) := by
  let α := (⟨δ,le_refl δ⟩ : Set.Iic δ)
  let e := ((a.stageEquiv α).trans ((a.restrict δ).limitEquiv α hl)).trans (a.boundedLimitEquiv δ).symm
  have he : ∀ x, e x = a.ordinalTower.toLimit δ x := fun x =>
    (a.boundedLimitEquiv δ).injective (by
      change a.boundedLimitEquiv δ ((a.boundedLimitEquiv δ).symm _) = _
      rw [LinearEquiv.apply_symm_apply, a.boundedLimitEquiv_toLimit]
      rfl)
  have hb : Function.Bijective (a.ordinalTower.toLimit δ) := by
    rw [← show (fun x => e x) = a.ordinalTower.toLimit δ from funext he]
    exact e.bijective
  exact (Shrink.linearEquiv.{_,u} _ Rᵐᵒᵖ).symm.bijective.comp hb

/-- At each successor, a section would give a section in the bounded construction. -/
theorem ordinalTower_no_section (α : Ordinal.{u})
    (ha : a.map (Ordinal.zero_le α) ≠ 0)
    (hHom : ∀ f : A α →ₗ[Rᵐᵒᵖ] A (succ α), f = 0) :
    ¬ ∃ s : a.ordinalStage α →ₗ[Rᵐᵒᵖ] a.ordinalStage (succ α),
      (a.ordinalTower.map (le_succ α)).comp s = LinearMap.id := by
  let δ := succ α
  let t := (⟨α,le_succ α⟩ : Set.Iic δ)
  let t' := nextStage t (lt_succ α)
  rintro ⟨s,hs⟩
  apply (a.restrict δ).no_section t (lt_succ α) ha hHom
  let s' := (a.stageEquiv t').toLinearMap.comp (s.comp (a.stageEquiv t).symm.toLinearMap)
  refine ⟨s',LinearMap.ext fun x => ?_⟩
  change (a.restrict δ).p (show t ≤ t' from le_succ α) (a.stageEquiv t' (s ((a.stageEquiv t).symm x))) = x
  rw [← a.stageEquiv_map (α := t) (β := t') (le_succ α)]
  exact (congrArg (a.stageEquiv t) (DFunLike.congr_fun hs ((a.stageEquiv t).symm x))).trans
    ((a.stageEquiv t).apply_symm_apply x)

end Cotorsion.InverseSystem
