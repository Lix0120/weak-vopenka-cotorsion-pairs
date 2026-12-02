import WvpCpc.GBC.RelationalHomName
import WvpCpc.GBC.MaximalDisjoint

namespace Cotorsion.GBC
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace ForcingOrder
variable (P : ForcingOrder h)

def Compatible (p q : M) := ∃ s, r s P.carrier ∧ P.Le s p ∧ P.Le s q

theorem compatible_symm {p q : M} (c : P.Compatible p q) : P.Compatible q p := by
  obtain ⟨s,ms,sp,sq⟩ := c
  exact ⟨s,ms,sq,sp⟩

theorem compatible_refl {p : M} (mp : r p P.carrier) : P.Compatible p p := ⟨p,mp,P.refl p mp,P.refl p mp⟩

theorem compatible_class {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) :
    {x | P.Compatible (a x) (b x)} ∈ classes := by
  apply h.exists_class
  let leq (v : M → M) (cv : h.ClassMap v) := (h.classMap_second.pair h (h.classMap_first.comp h cv)).membership h (h.classMap_const P.order)
  exact h.class_conj (h.classMap_second.membership h (h.classMap_const P.carrier)) (h.class_conj (leq a ca) (leq b cb))

end ForcingOrder

namespace Antichain
variable (C : M → M → Prop)

/-- Every two compatible members are equal. -/
def IsAntichain (A : M) := ∀ x, r x A → ∀ y, r y A → C x y → x=y

theorem antichain_class
    (cc : ∀ {a b : M → M}, h.ClassMap a → h.ClassMap b → {p | C (a p) (b p)} ∈ classes)
    {A : M → M} (cA : h.ClassMap A) : {p | IsAntichain (r:=r) C (A p)} ∈ classes := by
  apply h.all_mem_class cA
  apply h.all_mem_class (h.classMap_first.comp h cA)
  let x := h.classMap_first.comp h h.classMap_second
  exact h.implication_class (cc x h.classMap_second) (x.equalizer h h.classMap_second)

/-- A maximal antichain of W is predense in W. -/
theorem maximal
    (cc : ∀ {a b : M → M}, h.ClassMap a → h.ClassMap b → {p | C (a p) (b p)} ∈ classes)
    (W : M) (refl : ∀ x, r x W → C x x) (symm : ∀ ⦃x y⦄, C x y → C y x) :
    ∃ E, SubsetOf r E W ∧ IsAntichain (r:=r) C E ∧ ∀ x, r x W → ∃ y, r y E ∧ C x y := by
  obtain ⟨T,mem⟩ := h.separation _ (antichain_class C cc h.classMap_id) (h.powerSet W)
  have mt (a : M) : r a T ↔ SubsetOf r a W ∧ IsAntichain (r:=r) C a := (mem a).trans (and_congr_left' (h.mem_powerSet _ _))
  have emp := (mt h.emptySet).2 ⟨fun x m => (h.not_mem_empty x m).elim,fun x m => (h.not_mem_empty x m).elim⟩
  obtain ⟨E,mE,maximal⟩ := h.maximal_subset T ⟨_,emp⟩ (fun S _ sub cmp => by
    apply (mt _).2
    constructor
    · intro x mx
      obtain ⟨a,ma,xa⟩ := (h.mem_unionSet _ _).1 mx
      exact ((mt a).1 (sub _ ma)).1 x xa
    · intro x mx y my xy
      obtain ⟨a,ma,xa⟩ := (h.mem_unionSet _ _).1 mx
      obtain ⟨b,mb,yb⟩ := (h.mem_unionSet _ _).1 my
      rcases cmp a ma b mb with ab | ba
      · exact ((mt b).1 (sub _ mb)).2 x (ab _ xa) y yb xy
      · exact ((mt a).1 (sub _ ma)).2 x xa y (ba _ yb) xy)
  obtain ⟨sub,ant⟩ := (mt E).1 mE
  refine ⟨E,sub,ant,?_⟩
  intro x mx
  by_contra! disj
  have none : ¬r x E := fun m => disj x m (refl x mx)
  have mI : r (h.insertSet x E) T := by
    apply (mt _).2
    constructor
    · intro y my
      exact ((h.mem_insertSet _ _ _).1 my).elim (fun e => e ▸ mx) (sub _)
    · intro a ma b mb comp
      rcases (h.mem_insertSet _ _ _).1 ma with ea | ae
      · rcases (h.mem_insertSet _ _ _).1 mb with eb | be
        · exact ea.trans eb.symm
        · exact (disj b be (ea ▸ comp)).elim
      · rcases (h.mem_insertSet _ _ _).1 mb with eb | be
        · exact (disj a ae (eb ▸ symm comp)).elim
        · exact ant a ae b be comp
  exact none (maximal _ mI (fun z mz => (h.mem_insertSet x E z).2 (Or.inr mz)) ▸ (h.mem_insertSet x E x).2 (Or.inl rfl))

end Antichain
end
end Cotorsion.GBC
