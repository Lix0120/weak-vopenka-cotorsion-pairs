import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic

namespace Cotorsion.Colorings
open Cardinal Set
universe u
variable {P D : Type u} [Preorder P]

def Incompatible (p q : P) := ¬ ∃ r, r ≤ p ∧ r ≤ q

theorem Incompatible.symm {p q : P} (h : Incompatible p q) : Incompatible q p :=
  fun ⟨r,hr,hs⟩ => h ⟨r,hs,hr⟩

/-- The κ⁺-chain condition. -/
def ChainCondition (κ : Cardinal.{u}) (P : Type u) [Preorder P] :=
  ∀ a : Set P, a.Pairwise Incompatible → #a ≤ κ

theorem maximal_antichain (W : Set P) :
    ∃ a : Set P, a ⊆ W ∧ a.Pairwise Incompatible ∧ ∀ p ∈ W, ∃ q ∈ a, ¬ Incompatible p q := by
  classical
  let S := {a : Set P | a ⊆ W ∧ a.Pairwise Incompatible}
  obtain ⟨a,ha⟩ := zorn_subset S (by
    intro C hC hc
    refine ⟨⋃₀ C,⟨fun _ ⟨b,hb,hx⟩ => (hC hb).1 hx,?_⟩,fun _ hb => subset_sUnion_of_mem hb⟩
    · rintro x ⟨b,hb,hx⟩ y ⟨c,hc',hy⟩ hxy
      rcases eq_or_ne b c with rfl|hne
      · exact (hC hb).2 hx hy hxy
      · rcases hc hb hc' hne with h|h
        · exact (hC hc').2 (h hx) hy hxy
        · exact (hC hb).2 hx (h hy) hxy)
  refine ⟨a,ha.prop.1,ha.prop.2,fun p hp => ?_⟩
  by_contra! h
  have hnot : p ∉ a := fun hm => h p hm ⟨p,le_rfl,le_rfl⟩
  have hins : insert p a ∈ S := ⟨insert_subset hp ha.prop.1,by
    rw [pairwise_insert]
    exact ⟨ha.prop.2,fun q hq _ => ⟨h q hq,(h q hq).symm⟩⟩⟩
  exact hnot (ha.le_of_ge hins (subset_insert p a) (mem_insert p a))

structure Decisions (P D : Type u) [Preorder P] where
  bit : P → D → Bool → Prop
  mono : ∀ {p q x b}, q ≤ p → bit p x b → bit q x b
  unique : ∀ {p x b c}, bit p x b → bit p x c → b = c
  dense : ∀ p x, ∃ q ≤ p, ∃ b, bit q x b

namespace Decisions
variable (N : Decisions P D)

def forces (p : P) (x : D) (b : Bool) := ∀ q ≤ p, ∀ c, N.bit q x c → c = b

theorem forces_of_bit {p : P} {x : D} {b : Bool} (h : N.bit p x b) : N.forces p x b :=
  fun _ hq _ hc => N.unique hc (N.mono hq h)

theorem forces_mono {p q : P} {x : D} {b : Bool} (h : q ≤ p) (hb : N.forces p x b) : N.forces q x b :=
  fun r hr => hb r (hr.trans h)

theorem forces_unique {p : P} {x : D} {b c : Bool} (h : N.forces p x b) (k : N.forces p x c) : b = c := by
  obtain ⟨q,hq,v,hv⟩ := N.dense p x
  exact (h q hq v hv).symm.trans (k q hq v hv)

/-- Suppose the square has the κ⁺-chain condition. If the traces of a name on sets of size at most κ
are densely decided, the name is densely decided. -/
theorem approximation {κ : Cardinal.{u}} (cc : ChainCondition κ (P × P))
    (trace : ∀ p (a : Set D), #a ≤ κ → ∃ q ≤ p, ∀ x ∈ a, ∃ b, N.forces q x b) (p : P) :
    ∃ q ≤ p, ∀ x, ∃ b, N.forces q x b := by
  classical
  let W := {v : P × P | ∃ x, N.bit v.1 x true ∧ N.bit v.2 x false}
  obtain ⟨B,hB,ant,predense⟩ := maximal_antichain W
  choose x hx1 hx2 using fun v : B => hB v.prop
  have hcard : #(range x) ≤ κ := by
    exact (Cardinal.mk_range_le (f := x)).trans (cc B ant)
  obtain ⟨q,hq,ground⟩ := trace p (range x) hcard
  refine ⟨q,hq,fun y => ?_⟩
  by_contra! h
  have hsplit (b : Bool) : ∃ r ≤ q, N.bit r y (!b) := by
    have hh := h b
    unfold forces at hh
    push_neg at hh
    obtain ⟨r,hr,c,hc,hn⟩ := hh
    exact ⟨r,hr,by cases b <;> cases c <;> simp_all⟩
  obtain ⟨s,hs,hs'⟩ := hsplit false
  obtain ⟨t,ht,ht'⟩ := hsplit true
  obtain ⟨v,hv,compat⟩ := predense (s,t) ⟨y,hs',ht'⟩
  obtain ⟨u,hu,hv'⟩ := Classical.not_not.mp compat
  let z : B := ⟨v,hv⟩
  obtain ⟨b,hb⟩ := ground (x z) (mem_range_self z)
  have h₁ : true = b := hb u.1 (hu.1.trans hs) _ (N.mono hv'.1 (hx1 z))
  have h₂ : false = b := hb u.2 (hu.2.trans ht) _ (N.mono hv'.2 (hx2 z))
  exact Bool.noConfusion (h₁.trans h₂.symm)

end Decisions
end Cotorsion.Colorings
