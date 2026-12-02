import WvpCpc.GBC.ForcingApproximation

namespace Cotorsion.GBC.ForcingOrder
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

def lowerSet (p : M) := h.classSection ((h.classMap_second.pair h h.classMap_first).membership h (h.classMap_const P.order)) p P.carrier

theorem mem_lowerSet {p q : M} : r q (P.lowerSet p) ↔ r q P.carrier ∧ P.Le q p := by
  simp only [lowerSet,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

def below {p : M} (mp : r p P.carrier) : ForcingOrder h where
  carrier := P.lowerSet p
  order := h.interSet (h.product (P.lowerSet p) (P.lowerSet p)) P.order
  typed := fun _ m => (h.mem_interSet.1 m).1
  nonempty := ⟨p,P.mem_lowerSet.2 ⟨mp,P.refl p mp⟩⟩
  refl := fun v mv => h.mem_interSet.2 ⟨h.pair_mem_product.2 ⟨mv,mv⟩,P.refl v (P.mem_lowerSet.1 mv).1⟩
  trans := fun _ mv _ mw _ mz vw wz => h.mem_interSet.2 ⟨h.pair_mem_product.2 ⟨mv,mz⟩,
    P.trans _ (P.mem_lowerSet.1 mv).1 _ (P.mem_lowerSet.1 mw).1 _ (P.mem_lowerSet.1 mz).1
      (h.mem_interSet.1 vw).2 (h.mem_interSet.1 wz).2⟩
  antisymm := fun _ mv _ mw vw wv => P.antisymm _ (P.mem_lowerSet.1 mv).1 _ (P.mem_lowerSet.1 mw).1
    (h.mem_interSet.1 vw).2 (h.mem_interSet.1 wv).2

theorem below_le {p v w : M} (mp : r p P.carrier) (mv : r v (P.lowerSet p)) (mw : r w (P.lowerSet p)) :
    (P.below mp).Le v w ↔ P.Le v w := h.mem_interSet.trans ⟨And.right,fun m => ⟨h.pair_mem_product.2 ⟨mv,mw⟩,m⟩⟩

theorem below_compatible {p a b : M} (mp : r p P.carrier) (ma : r a (P.lowerSet p)) (mb : r b (P.lowerSet p)) :
    (P.below mp).Compatible a b ↔ P.Compatible a b := by
  constructor
  · rintro ⟨s,ml,sa,sb⟩
    exact ⟨s,(P.mem_lowerSet.1 ml).1,(P.below_le mp ml ma).1 sa,(P.below_le mp ml mb).1 sb⟩
  · rintro ⟨s,ms,sa,sb⟩
    obtain ⟨m,ap⟩ := P.mem_lowerSet.1 ma
    have ml := P.mem_lowerSet.2 ⟨ms,P.trans _ ms _ m _ mp sa ap⟩
    exact ⟨s,ml,(P.below_le mp ml ma).2 sa,(P.below_le mp ml mb).2 sb⟩

theorem squareCC_below {κ p : M} (cc : P.SquareCC κ) (mp : r p P.carrier) : (P.below mp).SquareCC κ := by
  intro E sub ant
  have components {v : M} (mv : r v E) : r (h.first v) (P.lowerSet p) ∧ r (h.second v) (P.lowerSet p) := by
    obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 (sub _ mv)
    simpa only [h.first_pair,h.second_pair] using And.intro ma mb
  apply cc E
  · intro v mv
    obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 (sub _ mv)
    exact h.pair_mem_product.2 ⟨(P.mem_lowerSet.1 ma).1,(P.mem_lowerSet.1 mb).1⟩
  · intro x mx y my c
    exact ant x mx y my ⟨(P.below_compatible mp (components mx).1 (components my).1).2 c.1,
      (P.below_compatible mp (components mx).2 (components my).2).2 c.2⟩

/-- The κ⁺-chain condition for P follows from the chain condition for its square. -/
theorem cc_of_square {κ E : M} (cc : P.SquareCC κ) (sub : SubsetOf r E P.carrier)
    (ant : Antichain.IsAntichain (r:=r) P.Compatible E) : CardLE h E κ := by
  let f (x : M) := h.opair x x
  have cf : h.ClassMap f := h.classMap_id.pair h h.classMap_id
  let B := h.classImage cf E
  have me {x : M} : r x B ↔ ∃ y, r y E ∧ f y=x := h.mem_classImage cf E x
  have size := cc B (fun x mx => by
    obtain ⟨v,mv,rfl⟩ := me.1 mx
    exact h.pair_mem_product.2 ⟨sub _ mv,sub _ mv⟩) (fun x mx y my c => by
      obtain ⟨v,mv,rfl⟩ := me.1 mx
      obtain ⟨w,mw,rfl⟩ := me.1 my
      exact congrArg f (ant v mv w mw (by simpa only [f,h.first_pair] using c.1)))
  exact (CardLE.of_classMap cf (fun x mx => me.2 ⟨x,mx,rfl⟩) (fun _ _ _ _ e => (h.opair_inj e).1)).trans size

end
end Cotorsion.GBC.ForcingOrder
