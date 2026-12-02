import WvpCpc.GBC.DependentRecursion
import WvpCpc.GBC.TowerProperties

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

namespace Model
theorem history_domain {F : Set M} {a s : M} (hs : History r F a s) : h.domain s = a := by
  apply h.extensional
  intro i
  rw [h.mem_domain]
  exact ⟨fun ⟨y,he⟩ => h.inDomain_opair.1 (hs.1 _ (h.graphEntry_iff.1 he)),fun hi => (hs.2.1 _ hi).exists⟩

theorem history_entry {F : Set M} {a s i : M} (hs : History r F a s) (hi : r i a) : GraphEntry r s i (h.value s i) := by
  obtain ⟨y,hy,uy⟩ := hs.2.1 i hi
  exact h.value_of_single_entry hy uy ▸ hy

theorem history_restrict_value {F : Set M} {a s i t j : M} (ha : OrdinalIn r a) (hs : History r F a s) (hi : r i a)
    (ht : Restricts r s i t) (hj : r j i) : h.value t j = h.value s j := by
  have hs' := h.restriction_history ha hs hi ht
  have e := ((hs'.2.1 _ hj).unique (h.history_entry hs' hj)
    ((h.restriction_entry ht _ _).2 ⟨h.history_entry hs (ha.1 _ hi _ hj),hj⟩))
  exact e

end Model

/-- An internal Ord-indexed tower of sets, with transition maps indexed by strict inequalities. -/
structure ClassSetTower where
  carrier : M → M
  transition : M → M
  carrier_class : h.ClassMap carrier
  transition_class : h.ClassMap transition
  func : ∀ a b, OrdinalIn r b → r a b → IsFunction r (carrier b) (carrier a) (transition (h.opair a b))
  comp : ∀ a b d, OrdinalIn r d → r b d → r a b → ∀ x, r x (carrier d) →
    h.value (transition (h.opair a b)) (h.value (transition (h.opair b d)) x) = h.value (transition (h.opair a d)) x
  surj_succ : ∀ a, OrdinalIn r a → ∀ x, r x (carrier a) → ∃ y, r y (carrier (h.successor a)) ∧ h.value (transition (h.opair a (h.successor a))) y = x
  limit : ∀ a, OrdinalIn r a → a ≠ h.emptySet → h.successor (h.unionSet a) ≠ a → ∀ s,
    (∀ p, r p s → InDomain r a p) → (∀ i, r i a → ∃! y, GraphEntry r s i y) →
    (∀ i, r i a → r (h.value s i) (carrier i)) →
    (∀ i, r i a → ∀ j, r j i → h.value (transition (h.opair j i)) (h.value s i) = h.value s j) →
    ∃ y, r y (carrier a) ∧ ∀ i, r i a → h.value (transition (h.opair i a)) y = h.value s i

namespace ClassSetTower
variable {h} (T : ClassSetTower h)
noncomputable section

def map (i j : M) := T.transition (h.opair i j)

private def Condition (b x s y : M) :=
  let a := h.domain s
  r y (T.carrier a) ∧ (∀ i, r i a → h.value (T.map i a) y = h.value s i) ∧
  (r a b → y = h.value (T.map a b) x) ∧ (a = b → y = x)

private def candidates (b x : M) : Set M := {p | ∃ s y, p = h.opair s y ∧ T.Condition b x s y}

private theorem rel_candidates {b x s y : M} : Rel r (T.candidates b x) s y ↔ T.Condition b x s y := by
  rw [h.rel_iff]
  exact ⟨fun ⟨s',y',e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨s,y,rfl,H⟩⟩

private theorem candidates_mem (b x : M) : T.candidates b x ∈ classes := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 3 := .ex 4 (.conj (.pred 0 (.pair (v 1) (v 4))) (AlgebraFormula.conjunction [
    .ex 5 (.conj (.pred 1 (.pair (v 4) (v 5))) (.mem (v 0) (v 5))),
    .allIn 6 (v 4) (.ex 7 (.conj (.pred 2 (.pair (.pair (v 6) (v 4)) (v 7))) (.eq (.app (v 7) (v 0)) (.app (v 1) (v 6))))),
    .imp (.mem (v 4) (v 2)) (.ex 7 (.conj (.pred 2 (.pair (.pair (v 4) (v 2)) (v 7))) (.eq (v 0) (.app (v 7) (v 3))))),
    .imp (.eq (v 4) (v 2)) (.eq (v 0) (v 3))]))
  let K := ![h.classGraph h.domain,h.classGraph T.carrier,h.classGraph T.transition]
  let σ : ℕ → Expr (Fin 4) := fun n => .var (match n with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3)
  apply h.graph_of_formula p K (fun i => by fin_cases i <;> first | exact h.classMap_domain | exact T.carrier_class | exact T.transition_class) σ ![b,x]
  intro s y
  have pairMem (f : M → M) (a b : M) : h.opair a b ∈ h.classGraph f ↔ b = f a := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,AlgebraFormula.conjunction,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,v,σ,K,pairMem,Condition,map]
  intro _ _
  rfl

private theorem next {b x : M} (ob : OrdinalIn r b) (hx : r x (T.carrier b)) (a : M) (ha : OrdinalIn r a)
    (s : M) (hs : History r (T.candidates b x) a s) : ∃ y, Rel r (T.candidates b x) s y := by
  simp_rw [T.rel_candidates,Condition,h.history_domain hs]
  have before (i : M) (hi : r i a) :
      r (h.value s i) (T.carrier i) ∧
      (∀ j, r j i → h.value (T.map j i) (h.value s i) = h.value s j) ∧
      (r i b → h.value s i = h.value (T.map i b) x) ∧ (i = b → h.value s i = x) := by
    obtain ⟨t,ht,et⟩ := hs.2.2 i hi _ (h.history_entry hs hi)
    have H := T.rel_candidates.1 et
    unfold Condition at H
    rw [h.history_domain (h.restriction_history ha hs hi ht)] at H
    exact ⟨H.1,fun j hj => (H.2.1 j hj).trans (h.history_restrict_value ha hs hi ht hj),H.2.2⟩
  rcases h.ordinal_trichotomy ha ob with ab | eq | ba
  · refine ⟨h.value (T.map a b) x,h.value_mem (T.func a b ob ab) hx,fun i hi => ?_,fun _ => rfl,fun e => (h.mem_irrefl b (e ▸ ab)).elim⟩
    exact (T.comp i a b ob ab hi x hx).trans ((before i hi).2.2.1 (ob.1 _ ab _ hi)).symm
  · subst a
    exact ⟨x,hx,fun i hi => ((before i hi).2.2.1 hi).symm,fun e => (h.mem_irrefl b e).elim,fun _ => rfl⟩
  · have ne : a ≠ b := fun e => h.mem_irrefl b (e ▸ ba)
    have nmem : ¬ r a b := fun ab => h.mem_irrefl a (ha.1 _ ba _ ab)
    have nz : a ≠ h.emptySet := fun e => h.not_mem_empty b (e ▸ ba)
    let d := h.unionSet a
    by_cases es : h.successor d = a
    · have da : r d a := es ▸ (h.mem_successor _ _).2 (Or.inl rfl)
      have od := Model.ordinal_mem ha da
      obtain ⟨y,hy,ey⟩ := T.surj_succ d od _ (before d da).1
      rw [es] at hy ey
      refine ⟨y,hy,fun i hi => ?_,fun bad => (nmem bad).elim,fun bad => (ne bad).elim⟩
      rcases (h.mem_successor _ _).1 (es ▸ hi : r i (h.successor d)) with e | id
      · exact e ▸ ey
      · have E := T.comp i d a ha da id y hy
        change h.value (T.map i d) (h.value (T.map d a) y) = h.value (T.map i a) y at E
        rw [show h.value (T.map d a) y = _ from ey] at E
        exact E.symm.trans ((before d da).2.1 i id)
    · obtain ⟨y,hy,ey⟩ := T.limit a ha nz es s hs.1 hs.2.1 (fun i hi => (before i hi).1) (fun i hi => (before i hi).2.1)
      exact ⟨y,hy,ey,fun bad => (nmem bad).elim,fun bad => (ne bad).elim⟩

/-- In every GBC model, all bonding maps of a continuous tower with onto successor maps are onto. -/
theorem surjective {a b : M} (ob : OrdinalIn r b) (ab : r a b) {x : M} (hx : r x (T.carrier a)) :
    ∃ y, r y (T.carrier b) ∧ h.value (T.map a b) y = x := by
  have oa := Model.ordinal_mem ob ab
  obtain ⟨G,_,_,rec⟩ := h.dependent_recursion (T.candidates_mem a x) (T.next oa hx)
  obtain ⟨ub,sb,isb,hsb,evb⟩ := rec b ob
  obtain ⟨ua,sa,_,hsa,eva⟩ := rec a oa
  obtain ⟨y,hy,_⟩ := ub
  obtain ⟨z,hz,uz⟩ := ua
  have hb := T.rel_candidates.1 (evb y hy)
  have ha := T.rel_candidates.1 (eva z hz)
  unfold Condition at ha hb
  rw [h.history_domain hsa] at ha
  rw [h.history_domain hsb] at hb
  exact ⟨y,hb.1,(hb.2.1 a ab).trans ((h.initial_value isb ab hz ⟨z,hz,uz⟩).trans (ha.2.2.2 rfl))⟩

end
end ClassSetTower
end Cotorsion.GBC
