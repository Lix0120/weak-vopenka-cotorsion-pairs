import WvpCpc.Tower.Critical

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
noncomputable section
variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

abbrev natSet (n : ℕ) : ZFSet.{u} := ordinalSet n
abbrev omegaSet : ZFSet.{u} := ordinalSet Ordinal.omega0

theorem natSet_injective : Function.Injective natSet.{u} := ordinalSet_injective.comp Nat.cast_injective

theorem mem_omegaSet {x : ZFSet.{u}} : x ∈ omegaSet ↔ ∃ n, natSet n = x := by
  rw [omegaSet,mem_ordinalSet_iff]
  exact ⟨fun ⟨i,hi,he⟩ => let ⟨n,hn⟩ := Ordinal.lt_omega0.mp hi; ⟨n,(congrArg ordinalSet hn.symm).trans he⟩,
    fun ⟨n,hn⟩ => ⟨n,Ordinal.nat_lt_omega0 n,hn⟩⟩

theorem natSet_succ (n : ℕ) : natSet (n+1) = ordinalSet (succ (n : Ordinal.{u})) :=
  congrArg ordinalSet (Nat.cast_succ n)

theorem J_transitive {D : ZFSet.{u}} (h : D.IsTransitive) : (J w D).IsTransitive :=
  (Law.transfer w (.all 0 (.var 2) (.all 1 (.var 0) (.mem (.var 1) (.var 2))) : Law (Fin 3)) ![∅,∅,D]).mpr h

theorem J_omega : J w omegaSet = omegaSet := by
  let p : Law (Fin 5) := .all 0 (.var 3) (.or (.eq (.var 0) (.var 4)) (.ex 1 (.var 0)
    (.and (.all 2 (.var 0) (.or (.mem (.var 2) (.var 1)) (.eq (.var 2) (.var 1))))
      (.all 2 (.var 1) (.mem (.var 2) (.var 0))))))
  have ground : p.holds ![∅,∅,∅,omegaSet,natSet 0] := by
    intro x hx
    obtain ⟨n,rfl⟩ := mem_omegaSet.mp hx
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      right
      refine ⟨natSet n,?_,?_,?_⟩
      · change natSet n ∈ natSet (n+1)
        rw [natSet_succ]; exact mem_ordSucc.mpr (.inr rfl)
      · change ∀ z ∈ natSet (n+1), z ∈ natSet n ∨ z = natSet n
        rw [natSet_succ]; exact fun _ => mem_ordSucc.mp
      · change ∀ z ∈ natSet n, z ∈ natSet (n+1)
        rw [natSet_succ]; exact fun _ hz => mem_ordSucc.mpr (.inl hz)
  have h := (Law.transfer w p _).mpr ground
  change ∀ x ∈ J w omegaSet, x = J w (natSet 0) ∨ ∃ y ∈ x,
    (∀ z ∈ x, z ∈ y ∨ z = y) ∧ (∀ z ∈ y, z ∈ x) at h
  rw [J_nat w 0] at h
  have trans : (J w omegaSet).IsTransitive := J_transitive w fun x hx z hz => by
    obtain ⟨i,hi,rfl⟩ := mem_ordinalSet_iff.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_ordinalSet_iff.mp hz
    exact ordinalSet_mem_iff.mpr (hj.trans hi)
  have finite (x : ZFSet.{u}) : x ∈ J w omegaSet → ∃ n, natSet n = x := by
    induction x using ZFSet.mem_wf.induction with
    | h x ih =>
      intro hx
      rcases h x hx with he | ⟨y,hy,he,hyx⟩
      · exact ⟨0,he.symm⟩
      · obtain ⟨n,rfl⟩ := ih y hy (trans.mem_trans hy hx)
        refine ⟨n+1,ZFSet.ext (fun z => ?_)⟩
        rw [natSet_succ,mem_ordSucc]
        exact ⟨fun hz => hz.elim (hyx z) (fun e => e ▸ hy),he z⟩
  ext x
  constructor
  · exact fun hx => mem_omegaSet.mpr (finite x hx)
  · intro hx
    obtain ⟨n,rfl⟩ := mem_omegaSet.mp hx
    have hfix : J w (natSet n) = natSet n := J_nat w n
    exact hfix ▸ (J_mem w).mpr hx

def seq (f : ℕ → ZFSet.{u}) := graph natSet f

theorem app_seq (f : ℕ → ZFSet.{u}) (n : ℕ) : app (seq f) (natSet n) = f n :=
  app_graph (b := f) natSet_injective n

theorem J_range_nat (f : ℕ → ZFSet.{u}) : J w (ZFSet.range f) = ZFSet.range (J w ∘ f) := by
  let p : Law (Fin 5) := .all 0 (.var 2) (.ex 1 (.var 3) (.eq (.app (.var 4) (.var 1)) (.var 0)))
  have h := (Law.transfer w p ![∅,∅,ZFSet.range f,omegaSet,seq f]).mpr (by
    intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨natSet n,mem_omegaSet.mpr ⟨n,rfl⟩,app_seq f n⟩)
  change ∀ x ∈ J w (ZFSet.range f), ∃ y ∈ J w omegaSet, app (J w (seq f)) y = x at h
  rw [J_omega] at h
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := h x hx
    obtain ⟨n,rfl⟩ := mem_omegaSet.mp hy
    rw [← show J w (natSet n) = natSet n from J_nat w n,← J_app,app_seq] at he
    exact ZFSet.mem_range.mpr ⟨n,he⟩
  · rintro hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact (J_mem w).mpr (ZFSet.mem_range.mpr ⟨n,rfl⟩)

theorem J_seq (f : ℕ → ZFSet.{u}) : J w (seq f) = seq (J w ∘ f) := by
  unfold seq graph
  rw [J_range_nat]
  apply congrArg ZFSet.range
  exact funext fun n => (J_pair w _ _).trans (congrArg₂ ZFSet.pair (J_nat w n) rfl)

theorem J_powerset (D : ZFSet.{u}) (h : ∀ x : ZFSet.{u}, x ⊆ J w D → x ∈ w.M) :
    J w D.powerset = (J w D).powerset := by
  let p : Law (Fin 4) := .iff (.mem (.var 0) (.var 1)) (.all 3 (.var 0) (.mem (.var 3) (.var 2)))
  have hh := Law.transfer_forall w p 0 ![∅,D.powerset,D,∅] (fun _ => ZFSet.mem_powerset)
  ext x
  rw [ZFSet.mem_powerset]
  exact ⟨fun hx => (hh ⟨x,w.transitive (w.j D.powerset).prop hx⟩).mp hx,
    fun hx => (hh ⟨x,h x hx⟩).mpr hx⟩

theorem J_sUnion (D : ZFSet.{u}) : J w D.sUnion = (J w D).sUnion := by
  let p : Law (Fin 4) := .iff (.mem (.var 0) (.var 1)) (.ex 3 (.var 2) (.mem (.var 0) (.var 3)))
  have hh := Law.transfer_forall w p 0 ![∅,D.sUnion,D,∅] (fun _ => ZFSet.mem_sUnion)
  ext x
  rw [ZFSet.mem_sUnion]
  refine ⟨fun hx => (hh ⟨x,w.transitive (w.j D.sUnion).prop hx⟩).mp hx,?_⟩
  rintro ⟨a,ha,hx⟩
  exact (hh ⟨x,w.transitive (w.transitive (w.j D).prop ha) hx⟩).mpr ⟨a,ha,hx⟩

end
end Cotorsion.InverseSystem.Material
