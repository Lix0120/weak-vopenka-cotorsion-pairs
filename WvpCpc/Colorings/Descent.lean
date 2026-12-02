import WvpCpc.Colorings.Approximation
import WvpCpc.Colorings.Restriction

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {P Q D : Type u} [Preorder P] [Preorder Q] [SemilatticeSup D] {κ : Cardinal.{u}}

theorem ChainCondition.of_injection (cc : ChainCondition κ Q) (f : P → Q) (inj : Function.Injective f)
    (pres : ∀ {p q : P}, Incompatible p q → Incompatible (f p) (f q)) : ChainCondition κ P := by
  intro a ha
  rw [← mk_image_eq (s := a) inj]
  apply cc
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  exact pres (ha hx hy (fun h => hxy (congrArg f h)))

theorem ChainCondition.of_square (cc : ChainCondition κ (P × P)) : ChainCondition κ P :=
  cc.of_injection (fun p => (p,p)) (fun _ _ h => congrArg Prod.fst h) (fun h ⟨r,hr,hs⟩ => h ⟨r.1,hr.1,hs.1⟩)

theorem ChainCondition.below_square (cc : ChainCondition κ (P × P)) (p : P) :
    ChainCondition κ (Iic p × Iic p) := by
  apply cc.of_injection (fun z : Iic p × Iic p => (z.1.val,z.2.val))
    (fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  rintro a b hn ⟨v,hv,hw⟩
  exact hn ⟨(⟨v.1,hv.1.trans a.1.prop⟩,⟨v.2,hv.2.trans a.2.prop⟩),hv,hw⟩

namespace Coloring
variable (c : Coloring D) (n : ℕ) (H : P → D → Prop)
variable (mono : ∀ {p q x}, q ≤ p → H p x → H q x)
variable (cof : ∀ p x, ∃ q ≤ p, ∃ y, x ≤ y ∧ H q y)
variable (bounded : ∀ p x y, H p x → H p y → x ≤ y → c.c x y ≤ n)

include mono cof bounded in
private theorem compatible_bits (p : P) (x y z : D) (hy : H p y) (hz : H p z) (xy : x ≤ y) (xz : x ≤ z) :
    x ∈ c.B n y ↔ x ∈ c.B n z := by
  obtain ⟨q,hq,w,hw,hh⟩ := cof p (y ⊔ z)
  have y₁ : y ≤ w := le_sup_left.trans hw
  have z₁ : z ≤ w := le_sup_right.trans hw
  have h₁ : y ∈ c.B n w := ⟨y₁,bounded q y w (mono hq hy) hh y₁⟩
  have h₂ : z ∈ c.B n w := ⟨z₁,bounded q z w (mono hq hz) hh z₁⟩
  rw [← c.restriction h₁,← c.restriction h₂]
  exact ⟨fun h => ⟨h.1,xz⟩,fun h => ⟨h.1,xy⟩⟩

include mono cof bounded in
noncomputable def hullDecisions : Decisions P D := by
  classical
  exact {
    bit := fun p x b => ∃ y, H p y ∧ x ≤ y ∧ decide (x ∈ c.B n y) = b
    mono := fun h ⟨y,hy,hxy,hb⟩ => ⟨y,mono h hy,hxy,hb⟩
    unique := by
      rintro p x _ _ ⟨y,hy,hxy,rfl⟩ ⟨z,hz,hxz,rfl⟩
      rw [propext (c.compatible_bits n H mono cof bounded p x y z hy hz hxy hxz)]
    dense := by
      intro p x
      obtain ⟨q,hq,y,hxy,hy⟩ := cof p x
      exact ⟨q,hq,_,y,hy,hxy,rfl⟩ }

include mono cof bounded in
theorem descent (cc : ChainCondition κ (P × P)) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) (p : P) :
    ∃ A : Set D, IsCofinal A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≤ y → c.c x y ≤ n := by
  classical
  let N := c.hullDecisions n H mono cof bounded
  have bit {q : P} {x y : D} (hy : H q y) (hxy : x ≤ y) : N.bit q x (decide (x ∈ c.B n y)) :=
    ⟨y,hy,hxy,rfl⟩
  obtain ⟨q,_,qall⟩ := N.approximation cc (fun r a ha => by
    obtain ⟨E,hE⟩ := upper a ha
    obtain ⟨t,ht,y,hEy,hy⟩ := cof r E
    exact ⟨t,ht,fun x hx => ⟨_,N.forces_of_bit (bit hy ((hE hx).trans hEy))⟩⟩) p
  let A := {x | N.forces q x true}
  refine ⟨A,fun x => ?_,fun x hx y hy hxy => ?_⟩
  · obtain ⟨r,hr,y,hxy,hy⟩ := cof q x
    obtain ⟨b,hb⟩ := qall y
    have bit' : N.bit r y true := (decide_eq_true (c.self_mem n y)) ▸ (bit hy le_rfl)
    refine ⟨y,?_,hxy⟩
    change N.forces q y true
    rw [hb r hr _ bit']
    exact hb
  · obtain ⟨r,hr,t,hyt,ht⟩ := cof q y
    exact c.B_bound (of_decide_eq_true (hx r hr _ (bit ht (hxy.trans hyt))))
      (of_decide_eq_true (hy r hr _ (bit ht hyt))) hxy

end Coloring
end Cotorsion.Colorings
