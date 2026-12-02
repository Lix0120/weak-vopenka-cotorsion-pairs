import WvpCpc.GBC.InternalCategoryRing
import WvpCpc.GBC.GraphSkeleton

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

private theorem injArrow_class (S : M) : {p | r (source h p) S ∧ r (target h p) S ∧
    r (arrow h p) (graphInjections h (source h p) (target h p))} ∈ classes :=
  let cs := h.classMap_first
  let ct := h.classMap_second.comp h h.classMap_first
  h.class_conj (cs.membership h (h.classMap_const S)) (h.class_conj (ct.membership h (h.classMap_const S))
    ((h.classMap_second.comp h h.classMap_second).membership h (classMap_graphInjections h cs ct)))

def injectiveArrows (I S : M) := (h.separation _ (injArrow_class h S) (arrows h I)).choose

theorem mem_injectiveArrows {I S t : M} : r t (injectiveArrows h I S) ↔
    r t (arrows h I) ∧ r (source h t) S ∧ r (target h t) S ∧ r (arrow h t) (graphInjections h (source h t) (target h t)) :=
  (h.separation _ (injArrow_class h S) (arrows h I)).choose_spec t

theorem injectiveArrows_id {I S X : M} (sub : SubsetOf r S (objects h I)) (xS : r X S) :
    r (identity h X) (injectiveArrows h I S) := by
  apply (mem_injectiveArrows h).2
  exact ⟨identity_mem h (sub _ xS),by simpa [identity] using xS,by simpa [identity] using xS,by
    simpa only [identity,arrow_tag,source_tag,target_tag] using graphInjection_id h ((mem_objects h).1 (sub _ xS)).2⟩

theorem injectiveArrows_comp {I S f g : M} (fS : r f (injectiveArrows h I S)) (gS : r g (injectiveArrows h I S))
    (eq : target h f = source h g) : r (comp h f g) (injectiveArrows h I S) := by
  obtain ⟨ff,fs,_,fi⟩ := (mem_injectiveArrows h).1 fS
  obtain ⟨gg,_,gt,gi⟩ := (mem_injectiveArrows h).1 gS
  have gf : IsGraph r (source h f) := by
    obtain ⟨X,hX,Y,hY,a,_,rfl⟩ := (mem_arrows h).1 ff
    exact (source_tag h _ _ _).symm ▸ ((mem_objects h).1 hX).2
  have gg' : IsGraph r (target h g) := by
    obtain ⟨X,hX,Y,hY,a,_,rfl⟩ := (mem_arrows h).1 gg
    exact (target_tag h _ _ _).symm ▸ ((mem_objects h).1 hY).2
  rw [←eq] at gi
  exact (mem_injectiveArrows h).2 ⟨comp_mem h ff gg eq,by simpa [comp] using fs,by simpa [comp] using gt,by
    simpa only [comp,source_tag,target_tag,arrow_tag] using graphInjection_comp h gf gg' fi gi⟩

def injectiveBasis (I S : M) :=
  h.unionPair (h.upair (Basis.one h) (Basis.one h)) (h.classImage (Basis.ofArrow_class h) (injectiveArrows h I S))

def injectiveCarrier (I S : M) := h.unionPair (h.upair (Basis.zero h) (Basis.zero h)) (injectiveBasis h I S)

theorem mem_injectiveBasis {I S x : M} : r x (injectiveBasis h I S) ↔
    x = Basis.one h ∨ ∃ t, r t (injectiveArrows h I S) ∧ Basis.ofArrow h t = x := by
  simp only [injectiveBasis,h.mem_unionPair,h.mem_upair,or_self,h.mem_classImage]

theorem mem_injectiveCarrier {I S x : M} : r x (injectiveCarrier h I S) ↔
    x = Basis.zero h ∨ r x (injectiveBasis h I S) := by
  simp only [injectiveCarrier,h.mem_unionPair,h.mem_upair,or_self]

private theorem carrier_sub {I S : M} : SubsetOf r (injectiveCarrier h I S) (Basis.monoid h I) := by
  intro x hx
  rcases (mem_injectiveCarrier h).1 hx with rfl | hx
  · exact (Basis.mem_monoid h).2 (Or.inl rfl)
  rcases (mem_injectiveBasis h).1 hx with rfl | ⟨t,ht,rfl⟩
  · exact (Basis.mem_monoid h).2 (Or.inr (Or.inl rfl))
  · exact (Basis.mem_monoid h).2 (Or.inr (Or.inr ⟨t,((mem_injectiveArrows h).1 ht).1,rfl⟩))

/-- The arrows of the category in §2 with a zero and a unit. For composable arrows, ba = b ∘ a. -/
def injectiveMonoid (I S : M) : MaterialMonoidWithZero h where
  carrier := injectiveCarrier h I S
  basis := injectiveBasis h I S
  zero := Basis.zero h
  one := Basis.one h
  mul := Basis.mul h
  mul_class := Basis.mul_class h
  nonzero x := by
    rw [mem_injectiveCarrier h]
    constructor
    · intro m
      refine ⟨Or.inr m,?_⟩
      rcases (mem_injectiveBasis h).1 m with rfl | ⟨_,_,rfl⟩
      · exact Basis.one_ne_zero h
      · exact Basis.ofArrow_ne_zero h _
    · exact fun ⟨m,ne⟩ => m.resolve_left ne
  zero_mem := (mem_injectiveCarrier h).2 (Or.inl rfl)
  one_mem := (mem_injectiveBasis h).2 (Or.inl rfl)
  zero_mul x _ := Basis.zero_mul h x
  mul_zero x _ := Basis.mul_zero h x
  one_mul x _ := Basis.one_mul h x
  mul_one x _ := Basis.mul_one h x
  assoc a b c := Basis.mul_assoc h (carrier_sub h _ a) (carrier_sub h _ b) (carrier_sub h _ c)
  closed := by
    intro a b ha hb
    rcases (mem_injectiveCarrier h).1 ha with rfl | ha'
    · exact (mem_injectiveCarrier h).2 (Or.inl (Basis.zero_mul h _))
    rcases (mem_injectiveBasis h).1 ha' with rfl | ⟨g,hg,rfl⟩
    · simpa only [Basis.one_mul] using hb
    rcases (mem_injectiveCarrier h).1 hb with rfl | hb'
    · exact (mem_injectiveCarrier h).2 (Or.inl (Basis.mul_zero h _))
    rcases (mem_injectiveBasis h).1 hb' with rfl | ⟨f,hf,rfl⟩
    · simpa only [Basis.mul_one] using ha
    rw [Basis.mul_arrows]
    split_ifs with e
    · exact (mem_injectiveCarrier h).2 (Or.inr ((mem_injectiveBasis h).2 (Or.inr ⟨_,injectiveArrows_comp h hf hg e,rfl⟩)))
    · exact (mem_injectiveCarrier h).2 (Or.inl rfl)

end
end Cotorsion.GBC.BoundedGraph
