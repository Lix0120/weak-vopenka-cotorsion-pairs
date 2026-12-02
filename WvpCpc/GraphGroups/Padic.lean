import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Cotorsion
open Cardinal Metric
open scoped Cardinal

/-- The open unit ball of ℚ₂ embeds in ℤ₂. -/
theorem continuum_le_padicInt : 𝔠 ≤ Cardinal.mk ℤ_[2] := by
  let s := Metric.ball (0 : ℚ_[2]) 1
  have hs : s.Nonempty := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  let f : s → ℤ_[2] := fun x => ⟨x.1,by
    have hx : dist x.1 0 < 1 := x.2
    have h : ‖x.1‖ < 1 := by rwa [dist_zero_right] at hx
    exact h.le⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : ℤ_[2] => z.1) h)
  exact (continuum_le_cardinal_of_isOpen ℚ_[2] Metric.isOpen_ball hs).trans (mk_le_of_injective hi)

/-- For every index set of cardinality at most the continuum, there is an algebraically independent
family of 2-adic integers with that index set. -/
theorem exists_algebraicIndependent_padicInt (ι : Type) (hi : Cardinal.mk ι ≤ 𝔠) :
    ∃ w : ι → ℤ_[2], AlgebraicIndependent ℤ w := by
  obtain ⟨J,x,hx⟩ := exists_isTranscendenceBasis' ℤ (Int.cast_injective (α := ℤ_[2]))
  have h : ℵ₀ < Cardinal.mk ℤ_[2] := aleph0_lt_continuum.trans_le continuum_le_padicInt
  haveI : Nonempty J := by
    by_contra! h'
    haveI := hx.isEmpty_iff_isAlgebraic.mp (not_nonempty_iff.mp h')
    have e := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℤ_[2]
    exact (not_le_of_gt h) (by simpa using e)
  have e : Cardinal.mk ℤ_[2] = max ℵ₀ (Cardinal.mk J) := by
    simpa [sup_assoc, sup_comm, sup_left_comm] using hx.lift_cardinalMk_eq_max_lift
  have hj : Cardinal.mk ι ≤ Cardinal.mk J := by
    rw [e] at h
    exact (hi.trans continuum_le_padicInt).trans (e.le.trans (max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le).le)
  obtain ⟨f⟩ := hj
  exact ⟨x ∘ f,hx.1.comp f f.injective⟩

end Cotorsion
