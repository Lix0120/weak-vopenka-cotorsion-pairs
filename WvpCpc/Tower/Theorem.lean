import Mathlib.Algebra.Ring.ULift
import WvpCpc.Tower.KunenBound
import WvpCpc.Tower.JonssonReflection
import WvpCpc.Tower.StrongSection
import WvpCpc.Wilson.Woodin
import WvpCpc.GraphGroups.AlmostFull

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
noncomputable section
variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

/-- A fixed ordinal δ below θ is below the critical point when M contains the power sets
needed for the local Kunen argument at δ. -/
theorem fixed_ordinal_lt_critical {δ θ : Ordinal.{u}} (hδ : δ < θ)
    (hβ : reflectionHeight θ ≤ β) (he : J w (ordinalSet δ) = ordinalSet δ) : δ < κ := by
  let X := powerHull (ordinalSet δ)
  have hb : X.powerset.powerset.rank < β := (hull_rank_bound hδ).trans_le hβ
  have hb' : X.rank < β := by
    simp only [ZFSet.rank_powerset] at hb
    exact ((lt_succ X.rank).trans (lt_succ _)).trans hb
  have hX : J w X = X := fixed_powerHull w he hb'
  apply small_of_hull_surjective w he hb'
  intro hκ
  letI : Infinite (Members X) := infinite_hull (fun n => (Ordinal.nat_lt_limit (critical_limit w) n).trans_le hκ)
  obtain ⟨F,hF⟩ := Wilson.exists_jonsson (powerHull_size (ordinalSet δ))
  exact fun _ hx => mem_range_J_of_jonsson w X hX (fixed_triple_power w hX hb) F hF hx

variable {S : Type u} [Ring S] {A : Ordinal.{u} → Type u}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] (T : InverseSystem S A)

/-- Theorem 1.1, (1) ⇒ (2). The stage maps need only be jointly injective at the nonzero limits. -/
theorem section_of_weakVopenka (hw : WeakVopenka.{u})
    (hc : ∀ δ, IsSuccLimit δ → Function.Injective (T.toLimit δ)) :
    ∃ κ : Ordinal.{u}, ∃ s : A κ →ₗ[S] A (succ κ), (T.map (le_succ κ)).comp s = LinearMap.id := by
  obtain ⟨δ,H⟩ := Wilson.strong_of_weakVopenka hw (towerClass T)
  let θ := height T δ
  obtain ⟨j⟩ := H (reflectionHeight θ)
  have hb : height T δ ≤ reflectionHeight θ := le_reflectionHeight θ
  have fixed {D : Type u} (he : J j (carrier D) = carrier D) (hd : (carrier D).rank < θ)
      (x : D) : J j (element x) = element x := by
    have h : Ordinal.type (@WellOrderingRel D) < θ := by simpa only [carrier,rank_ordinalSet] using hd
    exact fixed_ordinal j ((Ordinal.typein_lt_type _ x).trans (fixed_ordinal_lt_critical j h le_rfl he))
  refine ⟨δ,section_of_fixed_elements T j hb (succ_in_image j) ?_ ?_ (hc δ (critical_limit j))⟩
  · intro i hi x
    have he := J_field_of_fixed T j (fixed_stage T j hb hi) 0
    rw [field_carrier] at he
    exact fixed he (carrier_lt_height T ⟨i,hi.le.trans (le_succ δ)⟩) x
  · intro r
    have he := J_field_of_fixed T j (fixed_stage T j hb (critical_limit j).bot_lt) 4
    rw [field_scalars] at he
    exact fixed he (scalar_lt_height T δ) r

end
end Cotorsion.InverseSystem.Material

namespace Cotorsion
open Order
universe u

/-- Every continuous ordinal tower of right modules over a ring has a successor map with a section. -/
def ModuleTowerHasSection : Prop :=
  ∀ (R : Type u) [Ring R] (A : Ordinal.{u} → Type u) [∀ α, AddCommGroup (A α)] [∀ α, Module Rᵐᵒᵖ (A α)]
    (T : InverseSystem Rᵐᵒᵖ A), (∀ δ, IsSuccLimit δ → Function.Bijective (T.toLimit δ)) →
    ∃ κ : Ordinal.{u}, ∃ s : A κ →ₗ[Rᵐᵒᵖ] A (succ κ), (T.map (le_succ κ)).comp s = LinearMap.id

theorem theorem_1_1_one_implies_two (h : WeakVopenka.{u}) : ModuleTowerHasSection.{u} :=
  fun _ _ _ _ _ T hc => InverseSystem.Material.section_of_weakVopenka T h (fun δ hδ => (hc δ hδ).injective)

theorem theorem_1_1_two_implies_three (h : ModuleTowerHasSection.{u}) : AbelianTowerHasSection.{u}  := by
  intro A _ _ T hc
  let R := ULift.{u} ℤ
  let e : Rᵐᵒᵖ ≃+* ℤᵐᵒᵖ := RingEquiv.op ULift.ringEquiv
  letI (i : Ordinal.{u}) : Module Rᵐᵒᵖ (A i) := Module.compHom (A i) e.toRingHom
  let U : InverseSystem Rᵐᵒᵖ A :=
    { map := fun h => { toAddHom := (T.map h).toAddHom, map_smul' := fun r x => (T.map h).map_smul (e r) x }
      map_self := fun i => LinearMap.ext fun x => DFunLike.congr_fun (T.map_self i) x
      map_comp := fun i j => LinearMap.ext fun x => DFunLike.congr_fun (T.map_comp i j) x }
  have cont (i) (hi : IsSuccLimit i) : Function.Bijective (U.toLimit i) :=
    ((Shrink.linearEquiv.{_,u} (T.limit i) ℤᵐᵒᵖ).symm.bijective.of_comp_iff' (T.toLimit i)).mp (hc i hi)
  obtain ⟨i,s,hs⟩ := h R A U cont
  let L : A i →ₗ[ℤᵐᵒᵖ] A (succ i) :=
    { toAddHom := s.toAddHom
      map_smul' := fun r x => by
        obtain ⟨r,rfl⟩ := e.surjective r
        exact s.map_smul r x }
  exact ⟨i,L,LinearMap.ext fun x => DFunLike.congr_fun hs x⟩

/-- The equivalence of the three assertions in Theorem 1.1 at every universe level u. -/
theorem theorem_1_1 : (WeakVopenka.{u} ↔ ModuleTowerHasSection.{u}) ∧
    (ModuleTowerHasSection.{u} ↔ AbelianTowerHasSection.{u}) :=
  ⟨⟨theorem_1_1_one_implies_two,fun h => theorem_1_1_three_implies_one (theorem_1_1_two_implies_three h)⟩,
    ⟨theorem_1_1_two_implies_three,fun h => theorem_1_1_one_implies_two (theorem_1_1_three_implies_one h)⟩⟩

end Cotorsion
