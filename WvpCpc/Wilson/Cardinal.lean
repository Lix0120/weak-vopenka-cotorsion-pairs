import WvpCpc.Wilson.Woodin
import WvpCpc.Tower.Critical

namespace Cotorsion.Wilson
open InverseSystem.Material Cardinal Set Function
universe u
noncomputable section

/-- The critical point of the elementary embedding is an initial ordinal. -/
theorem StrongWitness.critical_cardinal {C : Set ZFSet.{u}} {κ β : Ordinal.{u}}
    (w : StrongWitness C κ β) : κ.card.ord = κ := by
  classical
  apply le_antisymm (ord_card_le _)
  by_contra! h
  let α := κ.card.ord
  have lt : α < κ := h
  have cardeq : #α.toType = #κ.toType := by simp [α]
  let q := (Cardinal.eq.mp cardeq).some
  let e : Set.Iio α ≃ Set.Iio κ := (Ordinal.enumIsoToType α).toEquiv.trans (q.trans (Ordinal.enumIsoToType κ).symm.toEquiv)
  let f := graph (fun i : Set.Iio α => ordinalSet i.val) (fun i => ordinalSet (e i).val)
  have ev (i : Set.Iio α) : app f (ordinalSet i.val) = ordinalSet (e i).val :=
    app_graph (a := fun i : Set.Iio α => ordinalSet i.val) (b := fun i => ordinalSet (e i).val)
      (ordinalSet_injective.comp Subtype.val_injective) i
  let p : Law (Fin 5) := .all 0 (.var 2) (.ex 1 (.var 3) (.eq (.app (.var 4) (.var 1)) (.var 0)))
  let v : Fin 5 → ZFSet.{u} := ![∅,∅,ordinalSet κ,ordinalSet α,f]
  have hp : p.holds v := by
    change ∀ y ∈ ordinalSet κ, ∃ x ∈ ordinalSet α, app f x = y
    intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_ordinalSet_iff.mp hy
    obtain ⟨i,hi⟩ := e.surjective ⟨γ,hγ⟩
    exact ⟨ordinalSet i.val,ordinalSet_mem_iff.mpr i.prop,(ev i).trans (congrArg (fun k : Iio κ => ordinalSet k.val) hi)⟩
  have hp' := (Law.transfer w p v).mpr hp
  change ∀ y ∈ J w (ordinalSet κ), ∃ x ∈ J w (ordinalSet α), app (J w f) x = y at hp'
  obtain ⟨x,hx,hval⟩ := hp' (ordinalSet κ) w.moved
  rw [fixed_ordinal w lt] at hx
  obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
  rw [← fixed_ordinal w (hi.trans lt),← J_app,ev ⟨i,hi⟩,fixed_ordinal w (e ⟨i,hi⟩).prop] at hval
  exact (e ⟨i,hi⟩).prop.ne (ordinalSet_injective hval)

/-- Wilson's WVP implication with the critical point indexed by a cardinal. -/
theorem strongCardinal_of_weakVopenka (wvp : WeakVopenka.{u}) (C : Set ZFSet.{u}) :
    ∃ κ : Cardinal.{u}, ∀ β, Nonempty (StrongWitness C κ.ord β) := by
  obtain ⟨κ,hw⟩ := strong_of_weakVopenka wvp C
  refine ⟨κ.card,?_⟩
  rw [(hw 0).some.critical_cardinal]
  exact hw

end
end Cotorsion.Wilson
