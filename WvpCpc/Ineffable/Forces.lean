import WvpCpc.Generic.HomName

namespace Cotorsion.Generic.HomName
open CategoryTheory
universe u v w
variable {S : Type v} {arity : S → ℕ} {P : Type w} [Preorder P]
variable {X Y Z : RelStructure.{u} arity} (n : Generic.HomName P X Y)

def Forces (p : P) (x : X.Carrier) (y : Y.Carrier) : Prop :=
  ∀ q ≤ p, ∀ z, n.decides q x z → z = y

theorem forces_mono {p q : P} {x y} (hp : q ≤ p) (h : n.Forces p x y) : n.Forces q x y :=
  fun r hr => h r (hr.trans hp)

theorem forces_of_decides {p x y} (h : n.decides p x y) : n.Forces p x y :=
  fun _ hq _ hz => n.functional hz (n.mono hq h)

theorem forces_value (p : P) (x : X.Carrier) : ∃ q ≤ p, ∃ y, n.Forces q x y := by
  obtain ⟨q,hq,y,hy⟩ := n.exists_value p x
  exact ⟨q,hq,y,n.forces_of_decides hy⟩

theorem forces_unique {p x y z} (h : n.Forces p x y) (h' : n.Forces p x z) : y = z := by
  obtain ⟨q,hq,v,hv⟩ := n.exists_value p x
  exact (h q hq v hv).symm.trans (h' q hq v hv)

theorem preserve_forces (p : P) (s : S) (x : Fin (arity s) → X.Carrier) (y : Fin (arity s) → Y.Carrier)
    (hx : X.rel s x) (hf : ∀ i, n.Forces p (x i) (y i)) : Y.rel s y := by
  classical
  have lower (I : Finset (Fin (arity s))) : ∃ q ≤ p, ∀ i ∈ I, n.decides q (x i) (y i) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      obtain ⟨r,hr,v,hv⟩ := n.exists_value q (x i)
      have e := hf i r (hr.trans hq) v hv
      subst v
      exact ⟨r,hr.trans hq,fun j hj => (Finset.mem_insert.mp hj).elim (fun he => he ▸ hv) (fun hj => n.mono hr (h j hj))⟩
  obtain ⟨q,_,hq⟩ := lower Finset.univ
  exact n.preserve s x y hx (fun i => hq i (Finset.mem_univ _))

def precomp (f : Z ⟶ X) : Generic.HomName P Z Y where
  decides p x := n.decides p (f.toFun x)
  mono h e := n.mono h e
  exists_value p x := n.exists_value p (f.toFun x)
  functional h e := n.functional h e
  preserve s x y h e := n.preserve s (f.toFun ∘ x) y (f.preserve s x h) e

end Cotorsion.Generic.HomName
