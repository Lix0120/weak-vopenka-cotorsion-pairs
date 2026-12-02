import WvpCpc.Tower.Critical

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
noncomputable section
variable {S : Type u} [Ring S] {A : Ordinal.{u} → Type u}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] (T : InverseSystem S A)

def height (κ : Ordinal.{u}) : Ordinal.{u} :=
  succ (max (succ κ) (max (boundedTower T (succ κ)).rank (max (carrier S).rank
    (ZFSet.range (fun i : Set.Iic (succ κ) => carrier (A i.val))).rank)))

theorem succ_lt_height (κ : Ordinal.{u}) : succ κ < height T κ :=
  (le_max_left _ _).trans_lt (lt_succ _)

theorem bounded_mem_V (κ : Ordinal.{u}) : boundedTower T (succ κ) ∈ V (height T κ) :=
  (mem_V _ _).mpr (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_succ _))

theorem scalar_lt_height (κ : Ordinal.{u}) : (carrier S).rank < height T κ :=
  ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (lt_succ _)

theorem carrier_lt_height {κ : Ordinal.{u}} (i : Set.Iic (succ κ)) : (carrier (A i.val)).rank < height T κ :=
  (ZFSet.rank_lt_of_mem (ZFSet.mem_range.mpr ⟨i,rfl⟩ :
    carrier (A i.val) ∈ ZFSet.range (fun i : Set.Iic (succ κ) => carrier (A i.val)))).trans_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_succ _))))

variable {κ β : Ordinal.{u}} (w : StrongWitness (towerClass T) κ β)

theorem J_field (a : ZFSet.{u}) (n : ℕ) : J w (field a n) = field (J w a) n := by
  rw [field,J_app,J_nat]

theorem ordinal_subset {α δ : Ordinal.{u}} (h : α ≤ δ) : ordinalSet α ⊆ ordinalSet δ := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
  exact ordinalSet_mem_iff.mpr (hi.trans_le h)

theorem J_ordinal_transitive (α : Ordinal.{u}) : (J w (ordinalSet α)).IsTransitive := by
  let p : Law (Fin 3) := .all 0 (.var 2) (.all 1 (.var 0) (.mem (.var 1) (.var 2)))
  apply (Law.transfer w p ![∅,∅,ordinalSet α]).mpr
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
  exact ordinal_subset hi.le hy

set_option maxHeartbeats 600000 in
/-- The two bounded towers agree at every common index. -/
theorem agreement (hβ : height T κ ≤ β) {i : Ordinal.{u}} (hi : i ≤ succ κ)
    (hj : ordinalSet i ∈ J w (ordinalSet (succ κ))) :
    app (J w (table T κ)) (ordinalSet i) = stage T i := by
  let D := (V β).sep (· ∈ towerClass T)
  let p : Law (Fin 7) := .all 0 (.var 2) (.all 1 (.app (.var 0) (.var 3))
    (.imp (.mem (.var 1) (.var 4)) (.eq (.app (.app (.var 0) (.var 5)) (.var 1)) (.app (.var 6) (.var 1)))))
  let v : Fin 7 → ZFSet := ![∅,∅,D,ordinalSet 0,ordinalSet (succ κ),ordinalSet (1 : ℕ),table T κ]
  have ground : p.holds v := by
    intro B hB x hx hκ
    obtain ⟨μ,rfl⟩ := (ZFSet.mem_sep.mp hB).2
    change x ∈ field (boundedTower T μ) 0 at hx
    rw [field_domain] at hx
    obtain ⟨a,ha,rfl⟩ := mem_ordinalSet_iff.mp hx
    change ordinalSet a ∈ ordinalSet (succ κ) at hκ
    change app (field (boundedTower T μ) 1) (ordinalSet a) = app (table T κ) (ordinalSet a)
    rw [field_table, app_table _ (lt_succ_iff.mp ha), app_table _ (lt_succ_iff.mp (ordinalSet_mem_iff.mp hκ))]
  have h := (Law.transfer w p v).mpr ground
  change ∀ B ∈ J w D, ∀ x ∈ app B (J w (ordinalSet 0)), x ∈ J w (ordinalSet (succ κ)) →
    app (app B (J w (ordinalSet (1 : ℕ)))) x = app (J w (table T κ)) x at h
  have hB : boundedTower T (succ κ) ∈ J w D :=
    (w.agrees _ (V_mono hβ (bounded_mem_V T κ))).mpr ⟨succ κ,rfl⟩
  have hx : ordinalSet i ∈ field (boundedTower T (succ κ)) 0 := by
    rw [field_domain,ordinalSet_mem_iff]; exact lt_succ_of_le hi
  rw [show J w (ordinalSet 0) = ordinalSet 0 from J_nat w 0,
    show J w (ordinalSet (1 : ℕ)) = ordinalSet (1 : ℕ) from J_nat w 1] at h
  exact (h _ hB _ hx hj).symm.trans (by change app (field (boundedTower T (succ κ)) 1) (ordinalSet i) = _; rw [field_table,app_table _ hi])

theorem fixed_stage (hβ : height T κ ≤ β) {i : Ordinal.{u}} (hi : i < κ) :
    J w (stage T i) = stage T i := by
  have ji := fixed_ordinal w hi
  have hm : ordinalSet i ∈ J w (ordinalSet (succ κ)) := ji ▸ (J_mem w).mpr
    (ordinalSet_mem_iff.mpr (hi.trans (lt_succ κ)))
  rw [← app_table T hi.le,J_app,ji,app_table T hi.le]
  exact agreement T w hβ (hi.le.trans (le_succ κ)) hm

theorem J_field_of_fixed {a : ZFSet.{u}} (ha : J w a = a) (n : ℕ) : J w (field a n) = field a n := by
  rw [J_field T w,ha]

/-- A fixed ordinal below β and below jκ is below κ. -/
theorem small_of_fixed {δ lam : Ordinal.{u}} (h : J w (ordinalSet δ) = ordinalSet δ)
    (hδ : δ < lam) (hj : ordinalSet lam ∈ J w (ordinalSet κ)) : δ < κ := by
  by_contra! he
  have hh := J_subset w (ordinal_subset he)
  have hm : ordinalSet lam ∈ J w (ordinalSet δ) := hh hj
  rw [h,ordinalSet_mem_iff] at hm
  exact hm.asymm hδ

end
end Cotorsion.InverseSystem.Material
