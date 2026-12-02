import WvpCpc.GBC.ForcingAntichains
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.ForcingOrder
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def ProductCompatible (P : ForcingOrder h) (x y : M) :=
  P.Compatible (h.first x) (h.first y) ∧ P.Compatible (h.second x) (h.second y)

/-- The κ⁺-chain condition for the square of P. -/
def SquareCC (P : ForcingOrder h) (κ : M) := ∀ E, SubsetOf r E (h.product P.carrier P.carrier) →
  Antichain.IsAntichain (r:=r) P.ProductCompatible E → CardLE h E κ

/-- Decisions for membership in a named subset of D. -/
structure BitName (P : ForcingOrder h) (D : M) where
  bit : M → M → Bool → Prop
  bit_class : ∀ {p x : M → M}, h.ClassMap p → h.ClassMap x → ∀ b, {t | bit (p t) (x t) b} ∈ classes
  mono : ∀ {p q x b}, r p P.carrier → r q P.carrier → P.Le q p → bit p x b → bit q x b
  unique : ∀ {p x b c}, bit p x b → bit p x c → b=c
  dense : ∀ p, r p P.carrier → ∀ x, r x D → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ b, bit q x b

namespace BitName
variable {P : ForcingOrder h} {D : M} (u : BitName P D)

def Forces (p x : M) (b : Bool) := ∀ q, r q P.carrier → P.Le q p → ∀ c, u.bit q x c → c=b

theorem forces_of_bit {p x : M} {b : Bool} (mp : r p P.carrier) (f : u.bit p x b) : u.Forces p x b :=
  fun _ mq qp _ g => u.unique g (u.mono mp mq qp f)

theorem forces_class {p x : M → M} (cp : h.ClassMap p) (cx : h.ClassMap x) (b : Bool) :
    {t | u.Forces (p t) (x t) b} ∈ classes := by
  apply h.all_mem_class (h.classMap_const _)
  apply h.implication_class ((h.classMap_second.pair h (h.classMap_first.comp h cp)).membership h (h.classMap_const _))
  cases b <;> first
    | convert h.class_neg (u.bit_class h.classMap_second (h.classMap_first.comp h cx) true) using 1; ext t; exact
        ⟨fun z v => Bool.noConfusion (z true v),fun z c v => by cases c <;> first | rfl | exact (z v).elim⟩
    | convert h.class_neg (u.bit_class h.classMap_second (h.classMap_first.comp h cx) false) using 1; ext t; exact
        ⟨fun z v => Bool.noConfusion (z false v),fun z c v => by cases c <;> first | rfl | exact (z v).elim⟩

/-- If P×P is κ⁺-cc, densely decided traces on subsets of size at most κ give a densely decided set. -/
theorem approximation {κ : M} (cc : P.SquareCC κ)
    (trace : ∀ p, r p P.carrier → ∀ A, SubsetOf r A D → CardLE h A κ →
      ∃ q, r q P.carrier ∧ P.Le q p ∧ ∀ x, r x A → ∃ b, u.Forces q x b)
    {p : M} (mp : r p P.carrier) :
    ∃ q, r q P.carrier ∧ P.Le q p ∧ ∀ x, r x D → ∃ b, u.Forces q x b := by
  classical
  let T (v x : M) := r x D ∧ u.bit (h.first v) x true ∧ u.bit (h.second v) x false
  let K := {z | T (h.first z) (h.second z)}
  have ck : K ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.class_conj (u.bit_class (h.classMap_first.comp h h.classMap_first) h.classMap_second true)
      (u.bit_class (h.classMap_first.comp h h.classMap_second) h.classMap_second false))
  obtain ⟨W,mW⟩ := h.separation _ (h.exists_class (P:=T) ck) (h.product P.carrier P.carrier)
  have ws {v : M} (mv : r v W) := ((mW v).1 mv).1
  have parts {v : M} (mv : r v W) : r (h.first v) P.carrier ∧ r (h.second v) P.carrier := by
    obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 (ws mv)
    simpa only [h.first_pair,h.second_pair] using And.intro ma mb
  obtain ⟨E,sub,ant,pred⟩ := Antichain.maximal (h:=h) P.ProductCompatible
    (fun ca cb => h.class_conj (P.compatible_class (ca.comp h h.classMap_first) (cb.comp h h.classMap_first))
      (P.compatible_class (ca.comp h h.classMap_second) (cb.comp h h.classMap_second))) W
    (fun _ w => ⟨P.compatible_refl (parts w).1,P.compatible_refl (parts w).2⟩)
    (fun {_ _} c => ⟨P.compatible_symm c.1,P.compatible_symm c.2⟩)
  obtain ⟨f,cf,pick⟩ := h.choiceMap ck
  have rel (v x : M) : Rel r K v x ↔ T v x := by simp only [h.rel_iff,K,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  have chosen {v : M} (mv : r v E) : T v (f v) := by
    apply (rel _ _).1 (pick v ?_)
    obtain ⟨x,hx⟩ := ((mW v).1 (sub v mv)).2
    exact ⟨x,(rel _ _).2 hx⟩
  obtain ⟨q,mq,qp,ground⟩ := trace p mp (h.classImage cf E) (fun x mx => by
    obtain ⟨v,mv,rfl⟩ := (h.mem_classImage cf _ _).1 mx
    exact (chosen mv).1) ((CardLE.image_le cf).trans (cc E (fun _ mv => ws (sub _ mv)) ant))
  refine ⟨q,mq,qp,?_⟩
  intro y _
  by_contra! none
  have splitBit (b : Bool) : ∃ s, r s P.carrier ∧ P.Le s q ∧ u.bit s y (!b) := by
    have n := none b
    unfold Forces at n
    push_neg at n
    obtain ⟨s,ms,sq,c,v,ne⟩ := n
    exact ⟨s,ms,sq,by cases b <;> cases c <;> simp_all⟩
  obtain ⟨s,ms,sq,pos⟩ := splitBit false
  obtain ⟨t,mt,tq,neg⟩ := splitBit true
  obtain ⟨v,mv,comp⟩ := pred (h.opair s t) ((mW _).2 ⟨h.pair_mem_product.2 ⟨ms,mt⟩,
    ⟨y,by simpa only [T,h.first_pair,h.second_pair] using And.intro ‹r y D› (And.intro pos neg)⟩⟩)
  obtain ⟨a,ma,as',av⟩ := comp.1
  obtain ⟨b,mb,bt,bv⟩ := comp.2
  rw [h.first_pair] at as'
  rw [h.second_pair] at bt
  obtain ⟨c,forced⟩ := ground (f v) ((h.mem_classImage cf _ _).2 ⟨v,mv,rfl⟩)
  have mv' := parts (sub v mv)
  have e := forced a ma (P.trans _ ma _ ms _ mq as' sq) true (u.mono mv'.1 ma av (chosen mv).2.1)
  have e' := forced b mb (P.trans _ mb _ mt _ mq bt tq) false (u.mono mv'.2 mb bv (chosen mv).2.2)
  exact Bool.noConfusion (e.trans e'.symm)

end BitName
end
end Cotorsion.GBC.ForcingOrder
