import WvpCpc.Tower.Agreement

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
noncomputable section
variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

def indexed {δ : Ordinal.{u}} (f : Set.Iic δ → ZFSet.{u}) := graph (fun i => ordinalSet i.val) f

theorem app_indexed {δ : Ordinal.{u}} (f : Set.Iic δ → ZFSet.{u}) (i : Set.Iic δ) :
    app (indexed f) (ordinalSet i.val) = f i :=
  app_graph (a := fun i : Set.Iic δ => ordinalSet i.val) (b := f) (ordinalSet_injective.comp Subtype.val_injective) i

/-- The value of j(f) at the new index t. -/
def value (t : ZFSet.{u}) (f : Set.Iic κ → ZFSet.{u}) := app (J w (indexed f)) t

variable {t : ZFSet.{u}} (ht : t ∈ J w (ordinalSet (succ κ)))

private theorem all_indices {δ : Ordinal.{u}} {P : ZFSet.{u} → Prop} (h : ∀ i : Set.Iic δ, P (ordinalSet i.val)) :
    ∀ x ∈ ordinalSet (succ δ), P x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
  exact h ⟨i,lt_succ_iff.mp hi⟩

include ht

theorem value_const (a : ZFSet.{u}) : value w t (fun _ => a) = J w a := by
  let p : Law (Fin 4) := .all 0 (.var 1) (.eq (.app (.var 2) (.var 0)) (.var 3))
  apply ((Law.transfer w p ![∅,ordinalSet (succ κ),indexed (δ := κ) (fun _ => a),a]).mpr ?_) t ht
  exact all_indices fun i => app_indexed _ i

theorem value_index : value w t (fun i => ordinalSet i.val) = t := by
  let p : Law (Fin 3) := .all 0 (.var 1) (.eq (.app (.var 2) (.var 0)) (.var 0))
  apply ((Law.transfer w p ![∅,ordinalSet (succ κ),indexed (δ := κ) (fun i => ordinalSet i.val)]).mpr ?_) t ht
  exact all_indices fun i => app_indexed _ i

theorem value_app (f g : Set.Iic κ → ZFSet.{u}) :
    value w t (fun i => app (f i) (g i)) = app (value w t f) (value w t g) := by
  let atIdx (a : Fin 5) : Expr (Fin 5) := .app (.var a) (.var 0)
  let p : Law (Fin 5) := .all 0 (.var 1) (.eq (atIdx 2) (.app (atIdx 3) (atIdx 4)))
  let h := fun i => app (f i) (g i)
  apply ((Law.transfer w p ![∅,ordinalSet (succ κ),indexed h,indexed f,indexed g]).mpr ?_) t ht
  apply all_indices
  intro i
  change app (indexed h) (ordinalSet i.val) = app (app (indexed f) (ordinalSet i.val)) (app (indexed g) (ordinalSet i.val))
  rw [app_indexed,app_indexed,app_indexed]

theorem value_mem (f g : Set.Iic κ → ZFSet.{u}) (h : ∀ i, f i ∈ g i) :
    value w t f ∈ value w t g := by
  let atIdx (a : Fin 4) : Expr (Fin 4) := .app (.var a) (.var 0)
  let p : Law (Fin 4) := .all 0 (.var 1) (.mem (atIdx 2) (atIdx 3))
  apply ((Law.transfer w p ![∅,ordinalSet (succ κ),indexed f,indexed g]).mpr ?_) t ht
  apply all_indices
  intro i
  change app (indexed f) (ordinalSet i.val) ∈ app (indexed g) (ordinalSet i.val)
  simpa only [app_indexed] using h i

theorem value_tail {ξ : Ordinal.{u}} (f g : Set.Iic κ → ZFSet.{u}) (h : ∀ i, ξ < i.val → f i = g i)
    (hξ : J w (ordinalSet ξ) ∈ t) : value w t f = value w t g := by
  let atIdx (a : Fin 5) : Expr (Fin 5) := .app (.var a) (.var 0)
  let p : Law (Fin 5) := .all 0 (.var 1) (.imp (.mem (.var 2) (.var 0)) (.eq (atIdx 3) (atIdx 4)))
  apply ((Law.transfer w p ![∅,ordinalSet (succ κ),ordinalSet ξ,indexed f,indexed g]).mpr ?_) t ht hξ
  apply all_indices
  intro i
  change ordinalSet ξ ∈ ordinalSet i.val → app (indexed f) (ordinalSet i.val) = app (indexed g) (ordinalSet i.val)
  simpa only [ordinalSet_mem_iff,app_indexed] using h i

theorem value_field (f : Set.Iic κ → ZFSet.{u}) (n : ℕ) :
    value w t (fun i => field (f i) n) = field (value w t f) n := by
  rw [field,value_app w ht f (fun _ => ordinalSet n),value_const w ht,J_nat]

end
end Cotorsion.InverseSystem.Material
