import WvpCpc.GBC.PowerCardinality
import WvpCpc.GBC.CoherentEndSum

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A vector is determined by a word covering its support and the corresponding word of coefficients. -/
theorem carrier_le_words (N : NaturalNumbers h) (I : M) (U : Fields M) :
    CardLE h (carrier N I U) (h.product (N.words I) (N.words (U 0))) := by
  let W (v w : M) := r w (N.words I) ∧ ∀ i, r i I → h.value v i≠U 1 → r i (h.range w)
  let C := {p | W (h.first p) (h.second p)}
  have cC : C ∈ classes := by
    apply h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    apply h.all_mem_class (h.classMap_const I)
    have val := (h.classMap_first.comp h h.classMap_first).apply h h.classMap_second
    exact h.implication_class (h.class_neg (val.equalizer h (h.classMap_const _)))
      (h.classMap_second.membership h ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_range))
  obtain ⟨w,cw,pick⟩ := h.choiceMap cC
  have rel (v b : M) : Rel r C v b ↔ W v b := by simp only [C,h.rel_iff,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  have chosen {v : M} (mv : r v (carrier N I U)) : W v (w v) := by
    obtain ⟨_,b,mb,valid⟩ := (mem_carrier N I U).1 mv
    exact (rel _ _).1 (pick v ⟨b,(rel _ _).2 ⟨mb,valid⟩⟩)
  apply CardLE.of_classMap (cw.pair h (h.classMap_compose cw h.classMap_id))
  · intro v mv
    have mw := (chosen mv).1
    obtain ⟨n,nn,fn⟩ := N.mem_words.1 mw
    exact h.pair_mem_product.2 ⟨mw,N.mem_words.2 ⟨n,nn,h.compose_function fn ((mem_carrier N I U).1 mv).1⟩⟩
  · intro v mv z mz eq
    obtain ⟨ew,ev⟩ := h.opair_inj eq
    change w v=w z at ew
    change h.compose (w v) v=h.compose (w z) z at ev
    rw [← ew] at ev
    obtain ⟨n,_,fn⟩ := N.mem_words.1 (chosen mv).1
    apply h.function_ext ((mem_carrier N I U).1 mv).1 ((mem_carrier N I U).1 mz).1
    intro i mi
    by_cases wi : r i (h.range (w v))
    · obtain ⟨a,ma,rfl⟩ := (FreeModule.word_range fn).1 wi
      exact (h.compose_value fn ma).symm.trans ((congrArg (fun g => h.value g a) ev).trans (h.compose_value fn ma))
    · have eV : h.value v i=U 1 := by by_contra ne; exact wi ((chosen mv).2 i mi ne)
      have eZ : h.value z i=U 1 := by by_contra ne; exact wi (ew.symm ▸ (chosen mz).2 i mi ne)
      exact eV.trans eZ.symm

/-- An infinite ordinal κ with |U| ≤ κ for the index set P(κ). -/
theorem exists_exponent (N : NaturalNumbers h) (U : Fields M) :
    ∃ κ, OrdinalIn r κ ∧ SubsetOf r N.set κ ∧ CardLE h (U 0) κ := by
  obtain ⟨a,f,oa,onto⟩ := ModelOps.enumeration_exists h (U 0)
  obtain ⟨g,inj,_⟩ := onto.section_injection
  let κ := h.ordinalBound (h.upair a N.set)
  have ok : OrdinalIn r κ := h.ordinalBound_ordinal _
  have ma : r a κ := h.lt_ordinalBound oa (h.mem_upair.2 (Or.inl rfl))
  have mn : r N.set κ := h.lt_ordinalBound N.ordinal (h.mem_upair.2 (Or.inr rfl))
  exact ⟨κ,ok,ok.1 _ mn,(show CardLE h (U 0) a from ⟨g,inj⟩).trans (CardLE.of_subset (ok.1 _ ma))⟩

theorem naturals_le_index (N : NaturalNumbers h) {κ : M} (inf : SubsetOf r N.set κ) :
    CardLE h N.set (h.powerSet κ) :=
  CardLE.of_subset (fun _ mn => (h.mem_powerSet _ _).2 (fun i mi => inf i (N.ordinal.1 _ mn _ mi)))

/-- The size of the direct sum indexed by θ = 2^κ, when |U| ≤ κ and κ is infinite. -/
theorem size_largeSum (N : NaturalNumbers h) (U : Fields M) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (small : CardLE h (U 0) κ) : CardLE h (carrier N (h.powerSet κ) U) (h.powerSet κ) := by
  have kpow : CardLE h κ (h.powerSet κ) := CardLE.of_classMap (NaturalNumbers.singleton_class h.classMap_id)
    (fun x mx => (h.mem_powerSet _ _).2 (fun i mi => (show i=x from or_self_iff.1 (h.mem_upair.1 mi)) ▸ mx))
    (fun x _ y _ eq => or_self_iff.1 (h.mem_upair.1 (eq ▸ h.mem_upair.2 (Or.inl rfl) : r x (h.upair y y))))
  exact (carrier_le_words N _ U).trans (CardLE.product_power_bound N ok inf
    (CardLE.words_power_bound N ok inf (CardLE.of_subset (fun _ m => m))) (CardLE.words_power_bound N ok inf (small.trans kpow)))

/-- The internal maps from U into a submodule of a finite power of G admit an injection into θ. -/
theorem hom_count (N : NaturalNumbers h) (R : RingFields M) (U K : Fields M) {κ n : M} (ok : OrdinalIn r κ)
    (inf : SubsetOf r N.set κ) (small : CardLE h (U 0) κ) (mn : r n N.set)
    (sub : SubsetOf r (K 0) (h.functions n (carrier N (h.powerSet κ) U))) :
    CardLE h (homsOf (h:=h) R U K) (h.powerSet κ) := by
  have finite : CardLE h n κ := CardLE.of_subset (fun i mi => inf i (N.ordinal.1 _ mn _ mi))
  have ksize := (CardLE.of_subset (h:=h) sub).trans (CardLE.power_power_bound N ok inf finite (size_largeSum N U ok inf small))
  exact (CardLE.of_subset (fun f mf => h.mem_functions.2 (mem_homs.1 mf).func)).trans (CardLE.power_power_bound N ok inf small ksize)

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
