import WvpCpc.Wilson.Language
import WvpCpc.Wilson.Critical

namespace Cotorsion.Wilson
open CategoryTheory Opposite Order Set
universe u
noncomputable section

private def closurePoint (f : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) :=
  let step (v : Ordinal.{u}) := max (succ v) (⨆ k : Iio v, f k.val)
  ⨆ n : ℕ, step^[n] α

private theorem lt_closurePoint (f : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) : α < closurePoint f α := by
  let step (v : Ordinal.{u}) := max (succ v) (⨆ k : Iio v, f k.val)
  have hstep : α < step α := (lt_succ α).trans_le (le_max_left _ _)
  exact hstep.trans_le (Ordinal.le_iSup (fun n : ℕ => step^[n] α) 1)

private theorem closurePoint_closed (f : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) {κ : Ordinal.{u}}
    (hκ : κ < closurePoint f α) : f κ ≤ closurePoint f α := by
  let step (v : Ordinal.{u}) := max (succ v) (⨆ k : Iio v, f k.val)
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (show κ < ⨆ n : ℕ, step^[n] α from hκ)
  have hle : f κ ≤ step (step^[n] α) := (Ordinal.le_iSup (fun k : Iio (step^[n] α) => f k.val) ⟨κ,hn⟩).trans (le_max_right _ _)
  apply hle.trans
  simpa only [Function.iterate_succ_apply'] using Ordinal.le_iSup (fun m : ℕ => step^[m] α) (n+1)

private def stages (f : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) : Ordinal.{u} :=
  closurePoint f (⨆ k : Iio α, stages f k.val)
termination_by α
decreasing_by exact k.2

private theorem stages_strictMono (f : Ordinal.{u} → Ordinal.{u}) : StrictMono (stages f) := by
  intro α β h
  calc
    stages f α ≤ ⨆ k : Iio β, stages f k.val := Ordinal.le_iSup (fun k : Iio β => stages f k.val) ⟨α,h⟩
    _ < closurePoint f _ := lt_closurePoint _ _
    _ = stages f β := (stages.eq_1 ..).symm

private theorem stages_closed (f : Ordinal.{u} → Ordinal.{u}) {α κ : Ordinal.{u}} (hκ : κ < stages f α) :
    f κ ≤ stages f α := by
  rw [stages.eq_1] at hκ ⊢
  exact closurePoint_closed _ _ hκ

/-- The WVP implication of Wilson's Theorem 1.6 relative to the ordinals, sets
and classes represented by Ordinal.{u}, ZFSet.{u} and Set ZFSet.{u}. -/
theorem strong_of_weakVopenka (wvp : WeakVopenka.{u}) (C : Set ZFSet.{u}) :
    ∃ κ : Ordinal.{u}, ∀ β, Nonempty (StrongWitness C κ β) := by
  classical
  by_contra! hn
  choose f hf using hn
  let s := stages f
  have inc : StrictMono s := stages_strictMono f
  let F := inc.monotone.functor.op ⋙ stageFunctor C
  obtain ⟨i,j,h,hh⟩ := exists_nontrivial wvp F
  have ne : ∀ e : s j.unop ≤ s i.unop, h ≠ stageRestriction C e := by
    intro e eq
    exact hh (homOfLE (inc.le_iff_le.mp e)).op eq.symm
  obtain ⟨κ,hκ,hw⟩ := Hom.strength_of_nontrivial h ne
  exact hf κ (hw (f κ) (stages_closed f hκ))

end
end Cotorsion.Wilson
