import WvpCpc.Tower.Elementarity
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

theorem J_mem {x y : ZFSet.{u}} : J w x ∈ J w y ↔ x ∈ y :=
  Law.transfer w (Law.mem (.var 0) (.var 1) : Law (Fin 2)) ![x,y]

theorem J_app (f x : ZFSet.{u}) : J w (app f x) = app (J w f) (J w x) :=
  (Law.transfer w (.eq (.var 0) (.app (.var 1) (.var 2)) : Law (Fin 3)) ![app f x,f,x]).mpr rfl

theorem J_pair (x y : ZFSet.{u}) : J w (ZFSet.pair x y) = ZFSet.pair (J w x) (J w y) :=
  (Law.transfer w (.eq (.var 0) (.pair (.var 1) (.var 2)) : Law (Fin 3)) ![ZFSet.pair x y,x,y]).mpr rfl

theorem J_subset {x y : ZFSet.{u}} (h : x ⊆ y) : J w x ⊆ J w y :=
  (Law.transfer w (.all 0 (.var 1) (.mem (.var 0) (.var 2)) : Law (Fin 3)) ![∅,x,y]).mpr h

theorem J_zero : J w (ordinalSet 0) = ordinalSet 0 := by
  have empty (x : ZFSet.{u}) : x ∉ ordinalSet 0 := fun hx =>
    let ⟨_,h,_⟩ := mem_ordinalSet_iff.mp hx; (not_lt_of_ge (Ordinal.zero_le _) h)
  have h := (Law.transfer w (.all 0 (.var 1) (.mem (.var 0) (.var 0)) : Law (Fin 2))
    ![∅,ordinalSet 0]).mpr (fun x hx => (empty x hx).elim)
  ext x
  exact ⟨fun hx => (ZFSet.mem_irrefl x (h x hx)).elim, fun hx => (empty x hx).elim⟩

theorem mem_ordSucc {x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ ordinalSet (succ α) ↔ x ∈ ordinalSet α ∨ x = ordinalSet α := by
  simp only [mem_ordinalSet_iff,lt_succ_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact hi.lt_or_eq.elim (fun h => .inl ⟨i,h,rfl⟩) (fun h => .inr (congrArg ordinalSet h))
  · rintro (⟨i,hi,rfl⟩|rfl); exacts [⟨i,hi.le,rfl⟩,⟨α,le_rfl,rfl⟩]

theorem J_mem_succ (α : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ J w (ordinalSet (succ α)) ↔ x ∈ J w (ordinalSet α) ∨ x = J w (ordinalSet α) := by
  have h := (Law.transfer w (.all 0 (.var 1) (.or (.mem (.var 0) (.var 2)) (.eq (.var 0) (.var 2))) :
      Law (Fin 3)) ![∅,ordinalSet (succ α),ordinalSet α]).mpr (fun _ hi => mem_ordSucc.mp hi)
  exact ⟨h x,fun h => h.elim (fun hi => J_subset w (fun _ h => mem_ordSucc.mpr (.inl h)) hi)
    (fun he => he ▸ (J_mem w).mpr (mem_ordSucc.mpr (.inr rfl)))⟩

theorem fixed_ordinal {α : Ordinal.{u}} (h : α < κ) : J w (ordinalSet α) = ordinalSet α :=
  w.fixed _ ((mem_V _ _).mpr (by simpa only [rank_ordinalSet] using h))

include w in
theorem critical_limit : IsSuccLimit κ := by
  rw [isSuccLimit_iff,isSuccPrelimit_iff_succ_ne]
  refine ⟨?_,?_⟩
  · rintro rfl
    have h := w.moved
    change ordinalSet 0 ∈ J w (ordinalSet 0) at h
    rw [J_zero] at h
    exact ZFSet.mem_irrefl _ h
  · rintro α rfl
    have h := (J_mem_succ w α _).mp w.moved
    rw [fixed_ordinal w (lt_succ α)] at h
    exact h.elim (fun he => (not_lt_of_ge (le_succ α)) (ordinalSet_mem_iff.mp he))
      (fun he => (lt_succ α).ne (ordinalSet_injective he).symm)

theorem J_nat (n : ℕ) : J w (ordinalSet n) = ordinalSet n :=
  fixed_ordinal w (Ordinal.nat_lt_limit (critical_limit w) n)

end Cotorsion.InverseSystem.Material
