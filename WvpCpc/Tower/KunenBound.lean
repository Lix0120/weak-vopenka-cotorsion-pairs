import WvpCpc.Tower.FixedOrdinal

namespace Cotorsion.InverseSystem.Material
open Order Wilson Cardinal
universe u
noncomputable section

def reflectionHeight (θ : Ordinal.{u}) : Ordinal.{u} :=
  succ (max θ (powerHull (V θ)).powerset.powerset.rank)

theorem le_reflectionHeight (θ : Ordinal.{u}) : θ ≤ reflectionHeight θ :=
  (le_max_left _ _).trans (le_succ _)

private theorem hull_mono {D E : ZFSet.{u}} (h : D ⊆ E) : powerHull D ⊆ powerHull E := by
  have hiter (n : ℕ) : ZFSet.powerset^[n] D ⊆ ZFSet.powerset^[n] E := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact fun _ hz => ZFSet.mem_powerset.mpr (fun _ hy => ih (ZFSet.mem_powerset.mp hz hy))
  intro x hx
  obtain ⟨n,hn⟩ := mem_powerHull.mp hx
  exact mem_powerHull.mpr ⟨n,hiter n hn⟩

theorem hull_rank_bound {δ θ : Ordinal.{u}} (h : δ < θ) :
    (powerHull (ordinalSet δ)).powerset.powerset.rank < reflectionHeight θ := by
  have sub : ordinalSet δ ⊆ V θ := fun x hx => (mem_V θ _).mpr ((ZFSet.rank_lt_of_mem hx).trans
    (by simpa only [rank_ordinalSet] using h))
  apply lt_of_le_of_lt _ ((le_max_right _ _).trans_lt (lt_succ _))
  simp only [ZFSet.rank_powerset,succ_le_succ_iff]
  exact ZFSet.rank_mono (hull_mono sub)

theorem infinite_hull {δ : Ordinal.{u}} (hδ : ∀ n : ℕ, (n : Ordinal) < δ) :
    Infinite (Members (powerHull (ordinalSet δ))) := by
  have hm (n : ℕ) : natSet n ∈ powerHull (ordinalSet δ) := mem_powerHull.mpr ⟨0,ordinalSet_mem_iff.mpr (hδ n)⟩
  let f n := (exists_memberVal (hm n)).choose
  have hf (n : ℕ) : memberVal _ (f n) = natSet n := (exists_memberVal (hm n)).choose_spec
  exact Infinite.of_injective f (fun a b h => natSet_injective ((hf a).symm.trans ((congrArg (memberVal _) h).trans (hf b))))

variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

/-- The fixed-ordinal step of the local Kunen argument. -/
theorem small_of_hull_surjective {δ : Ordinal.{u}} (he : J w (ordinalSet δ) = ordinalSet δ)
    (hβ : (powerHull (ordinalSet δ)).rank < β)
    (h : κ ≤ δ → ∀ x ∈ powerHull (ordinalSet δ), ∃ a ∈ powerHull (ordinalSet δ), J w a = x) : δ < κ := by
  by_contra! hκ
  let X := powerHull (ordinalSet δ)
  have hX : J w X = X := fixed_powerHull w he hβ
  have hk : ordinalSet κ ∈ X := by
    rcases hκ.lt_or_eq with hl | rfl
    · exact mem_powerHull.mpr ⟨0,ordinalSet_mem_iff.mpr hl⟩
    · exact mem_powerHull.mpr ⟨1,ZFSet.mem_powerset.mpr (fun _ hm => hm)⟩
  have hfix := fixed_of_onto w hX (powerHull_transitive (ordinal_transitive δ)) (h hκ) _ hk
  have moved : ordinalSet κ ∈ J w (ordinalSet κ) := w.moved
  rw [hfix] at moved
  exact ZFSet.mem_irrefl _ moved

/-- The power set, the second power set and the third power set are correct below β. -/
theorem fixed_triple_power {X : ZFSet.{u}} (h : J w X = X) (hb : X.powerset.powerset.rank < β) :
    J w X.powerset.powerset.powerset = X.powerset.powerset.powerset := by
  have h₂ : X.powerset.rank < X.powerset.powerset.rank := by rw [ZFSet.rank_powerset X.powerset]; exact lt_succ _
  have h₁ : X.rank < X.powerset.rank := by rw [ZFSet.rank_powerset]; exact lt_succ _
  exact fixed_power w (fixed_power w (fixed_power w h (h₁.trans (h₂.trans hb))) (h₂.trans hb)) hb

end
end Cotorsion.InverseSystem.Material
