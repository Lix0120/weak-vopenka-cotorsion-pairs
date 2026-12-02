import WvpCpc.GBC.RelationalTransport
import WvpCpc.GBC.IncreasingSizes

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

private def Equivalent (i K : M) := (∃ f, L.Hom (T.obj i) K f) ∧ ∃ g, L.Hom K (T.obj i) g

private theorem equivalent_class {i K : M → M} (ci : h.ClassMap i) (cK : h.ClassMap K) :
    {p | T.Equivalent (i p) (K p)} ∈ classes := h.class_conj
  (h.exists_class (L.hom_class (h.classMap_first.comp h (ci.comp h T.obj_class)) (h.classMap_first.comp h cK) h.classMap_second))
  (h.exists_class (L.hom_class (h.classMap_first.comp h cK) (h.classMap_first.comp h (ci.comp h T.obj_class)) h.classMap_second))

private theorem index_unique {i j K : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j) (hi : T.Equivalent i K) (hj : T.Equivalent j K) : i=j := by
  obtain ⟨⟨_,a⟩,_,a'⟩ := hi
  obtain ⟨⟨_,b⟩,_,b'⟩ := hj
  rcases h.ordinal_trichotomy oi oj with lt | eq | gt
  · exact (T.no_up oj lt (a.comp (T.structureAt i oi) b')).elim
  · exact eq
  · exact (T.no_up oi gt (b.comp (T.structureAt j oj) a')).elim

theorem size_bound : ∃ b : M → M, h.ClassMap b ∧ ∀ X, OrdinalIn r (b X) ∧
    ∀ i, OrdinalIn r i → (r (b X) i ∨ b X=i) → ∀ f, ¬Injection h (h.first (T.obj i)) X f := by
  let P := {p | OrdinalIn r (h.second p) ∧ T.Equivalent (h.second p) (h.first p)}
  have cP : P ∈ classes := h.class_conj (h.classMap_second.preimage h h.ordinalClass_mem)
    (T.equivalent_class h.classMap_second h.classMap_first)
  obtain ⟨a,ca,choose⟩ := h.choiceMap cP
  let b (X : M) := h.ordinalBound (h.classImage ca (L.structuresOnSubsets X))
  have rel (K i : M) : Rel r P K i ↔ OrdinalIn r i ∧ T.Equivalent i K := by simp [P,h.rel_iff]
  refine ⟨b,(h.classMap_classImage ca L.structuresOnSubsets_class).comp h h.classMap_ordinalBound,fun X => ⟨h.ordinalBound_ordinal _,?_⟩⟩
  intro i oi above f inj
  obtain ⟨K,mK,_,hf,g,hg,_⟩ := L.structure_on_subset (T.structureAt i oi) inj
  have eqv : T.Equivalent i K := ⟨⟨f,hf⟩,g,hg⟩
  obtain ⟨oa,ha⟩ := (rel _ _).1 (choose K ⟨i,(rel _ _).2 ⟨oi,eqv⟩⟩)
  have below := h.lt_ordinalBound oi ((h.mem_classImage ca _ _).2 ⟨K,mK,T.index_unique oa oi ha eqv⟩)
  exact h.mem_irrefl i (((h.ordinal_subset (h.ordinalBound_ordinal _) oi).2 above) _ below)

include T in
/-- In §3 the reverse system can be chosen above any given size, with strict
growth of the vertex cardinalities. All homomorphism names still agree with
the chosen ground maps. -/
theorem thin (X : M) : ∃ U : L.GenericReverseSystem,
    (∀ i, OrdinalIn r i → ∀ f, ¬Injection h (h.first (U.obj i)) X f) ∧
    ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (U.obj j)) (h.first (U.obj i)) f := by
  obtain ⟨b,cb,lb⟩ := T.size_bound
  obtain ⟨t,ct,ord,_,inc,big,growth⟩ := ModelOps.increasing_sizes (T.obj_class.comp h h.classMap_first) cb lb X
  let A (p : M) := T.map (t (h.first p)) (t (h.second p))
  let U : L.GenericReverseSystem := {
    obj := T.obj ∘ t
    arrow := A
    obj_class := ct.comp h T.obj_class
    arrow_class := ((h.classMap_first.comp h ct).pair h (h.classMap_second.comp h ct)).comp h T.arrow_class
    structureAt i oi := T.structureAt (t i) (ord _ oi)
    hom i j oj ij := by simpa only [A,h.first_pair,h.second_pair] using T.hom (t i) (t j) (ord _ oj) (ij.imp (inc _ oj _) (congrArg t))
    names i oi j oj P d nd := by
      obtain ⟨ij,agree⟩ := T.names (t i) (ord _ oi) (t j) (ord _ oj) P d nd
      refine ⟨?_,by simpa only [A,h.first_pair,h.second_pair] using agree⟩
      rcases h.ordinal_trichotomy oi oj with lt | eq | gt
      · exact Or.inl lt
      · exact Or.inr eq
      · have ji := inc i oi j gt
        exact (h.mem_irrefl _ (((h.ordinal_subset (ord i oi) (ord j oj)).2 ij) _ ji)).elim }
  exact ⟨U,big,growth⟩

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
