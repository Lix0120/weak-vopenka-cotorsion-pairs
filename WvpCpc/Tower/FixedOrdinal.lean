import WvpCpc.Tower.Members
import WvpCpc.Wilson.Jonsson

namespace Cotorsion.InverseSystem.Material
open Order Wilson Cardinal
universe u
noncomputable section

/-- The union of the finite power-set iterates of D. If D is transitive, the union is transitive. -/
def powerHull (D : ZFSet.{u}) := (ZFSet.range (fun n : ℕ => ZFSet.powerset^[n] D)).sUnion

theorem mem_powerHull {D x : ZFSet.{u}} : x ∈ powerHull D ↔ ∃ n : ℕ, x ∈ ZFSet.powerset^[n] D := by
  simp only [powerHull,ZFSet.mem_sUnion,ZFSet.mem_range,Set.mem_range]
  exact ⟨fun ⟨_,⟨n,h⟩,hx⟩ => ⟨n,h ▸ hx⟩,fun ⟨n,h⟩ => ⟨_,⟨n,rfl⟩,h⟩⟩

theorem powerHull_transitive {D : ZFSet.{u}} (hD : D.IsTransitive) : (powerHull D).IsTransitive := by
  have h (n : ℕ) : (ZFSet.powerset^[n] D).IsTransitive := by
    induction n with
    | zero => exact hD
    | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.powerset
  intro x hx y hy
  obtain ⟨n,hn⟩ := mem_powerHull.mp hx
  exact mem_powerHull.mpr ⟨n,(h n).mem_trans hy hn⟩

theorem powerHull_size (D : ZFSet.{u}) : #(Set (Members (powerHull D))) ≤ #(ℕ → Members (powerHull D)) := by
  classical
  let cut (s : Set (Members (powerHull D))) (n : ℕ) :=
    (ZFSet.powerset^[n] D).sep (fun z => ∃ a ∈ s, memberVal _ a = z)
  have hm (s n) : cut s n ∈ powerHull D :=
    mem_powerHull.mpr ⟨n+1,by rw [Function.iterate_succ_apply']; exact ZFSet.mem_powerset.mpr (fun _ h => (ZFSet.mem_sep.mp h).1)⟩
  let e (s n) := (exists_memberVal (hm s n)).choose
  have he (s n) : memberVal _ (e s n) = cut s n := (exists_memberVal (hm s n)).choose_spec
  apply mk_le_of_injective (f := e)
  intro s t eq
  ext a
  obtain ⟨n,hn⟩ := mem_powerHull.mp (memberVal_mem _ a)
  have h : cut s n = cut t n := (he s n).symm.trans ((congrArg (memberVal _) (congrFun eq n)).trans (he t n))
  have iff_cut (q) : memberVal _ a ∈ cut q n ↔ a ∈ q := by
    dsimp only [cut]
    rw [ZFSet.mem_sep]
    refine ⟨fun ⟨_,b,hb,he⟩ => (memberVal _).injective he ▸ hb,fun ha => ⟨hn,a,ha,rfl⟩⟩
  rw [← iff_cut s,h,iff_cut t]

theorem ordinal_transitive (α : Ordinal.{u}) : (ordinalSet α).IsTransitive := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_ordinalSet_iff.mp hy
  exact ordinalSet_mem_iff.mpr (hj.trans hi)

theorem ordinal_isOrdinal (α : Ordinal.{u}) : (ordinalSet α).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
  exact ⟨ordinal_transitive α,fun _ hx => let ⟨i,_,he⟩ := mem_ordinalSet_iff.mp hx; he ▸ ordinal_transitive i⟩

variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

theorem J_isOrdinal (α : Ordinal.{u}) : (J w (ordinalSet α)).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
  refine ⟨J_transitive w (ordinal_transitive α),?_⟩
  let p : Law (Fin 4) := .all 0 (.var 3) (.all 1 (.var 0) (.all 2 (.var 1) (.mem (.var 2) (.var 0))))
  exact (Law.transfer w p ![∅,∅,∅,ordinalSet α]).mpr (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ordinal_isOrdinal α)).2

theorem succ_in_image : ordinalSet (succ κ) ∈ J w (ordinalSet (succ κ)) := by
  apply (J_mem_succ w _ _).mpr
  have h : ordinalSet (succ κ) ⊆ J w (ordinalSet κ) := by
    intro x hx
    exact (mem_ordSucc.mp hx).elim (fun h => (J_isOrdinal w κ).mem_trans h w.moved) (fun he => he ▸ w.moved)
  exact ((ordinal_isOrdinal (succ κ)).subset_iff_eq_or_mem (J_isOrdinal w κ)).mp h |>.symm

theorem fixed_power {D : ZFSet.{u}} (hD : J w D = D) (hb : D.rank < β) : J w D.powerset = D.powerset := by
  rw [J_powerset w D (fun x hx => w.contains ((mem_V _ _).mpr ((ZFSet.rank_mono (hD ▸ hx)).trans_lt hb))),hD]

theorem fixed_powerHull {D : ZFSet.{u}} (hD : J w D = D) (hb : (powerHull D).rank < β) :
    J w (powerHull D) = powerHull D := by
  have hi (n : ℕ) : J w (ZFSet.powerset^[n] D) = ZFSet.powerset^[n] D := by
    induction n with
    | zero => exact hD
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fixed_power w ih ((ZFSet.rank_mono (fun _ hx => mem_powerHull.mpr ⟨n,hx⟩)).trans_lt hb)
  unfold powerHull
  rw [J_sUnion,J_range_nat]
  exact congrArg ZFSet.sUnion (congrArg ZFSet.range (funext hi))

/-- Suppose X is transitive, J(X) = X, and J maps X onto X. By foundation, J(x) = x for every x ∈ X. -/
theorem fixed_of_onto {X : ZFSet.{u}} (hX : J w X = X) (ht : X.IsTransitive)
    (ho : ∀ z ∈ X, ∃ a ∈ X, J w a = z) (x : ZFSet.{u}) : x ∈ X → J w x = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro hx
    have hj : J w x ∈ X := hX ▸ (J_mem w).mpr hx
    ext y
    constructor
    · intro hy
      obtain ⟨a,_,rfl⟩ := ho y (ht.mem_trans hy hj)
      have ha := (J_mem w).mp hy
      rw [ih a ha (ht.mem_trans ha hx)]
      exact ha
    · intro hy
      have he := ih y hy (ht.mem_trans hy hx)
      exact he ▸ (J_mem w).mpr hy

end
end Cotorsion.InverseSystem.Material
