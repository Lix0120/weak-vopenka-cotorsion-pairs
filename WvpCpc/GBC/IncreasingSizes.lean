import WvpCpc.GBC.WilsonCardinal
import WvpCpc.GBC.WilsonOrdinals
import WvpCpc.GBC.WilsonFinite

namespace Cotorsion.GBC.Wilson.ModelOps
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A subsequence of strictly increasing cardinalities above the size of X. -/
theorem increasing_sizes {vertices b : M → M} (vc : h.ClassMap vertices) (bc : h.ClassMap b)
    (large : ∀ X, OrdinalIn r (b X) ∧ ∀ i, OrdinalIn r i → (r (b X) i ∨ b X = i) →
      ∀ f, ¬ Injection h (vertices i) X f) (X : M) :
    ∃ t : M → M, h.ClassMap t ∧ (∀ a, OrdinalIn r a → OrdinalIn r (t a)) ∧
      (∀ a, OrdinalIn r a → r a (t a)) ∧
      (∀ a, OrdinalIn r a → ∀ i, r i a → r (t i) (t a)) ∧
      (∀ a, OrdinalIn r a → ∀ f, ¬ Injection h (vertices (t a)) X f) ∧
      ∀ a, OrdinalIn r a → ∀ i, r i a → ∀ f, ¬ Injection h (vertices (t a)) (vertices (t i)) f := by
  let U (s : M) := h.unionPair X (h.unionSet (h.classImage vc (h.range s)))
  have cu : h.ClassMap U := h.classMap_unionPair (h.classMap_const _) ((h.classMap_classImage vc h.classMap_range).comp h h.classMap_unionSet)
  let A (s : M) := h.unionPair (h.range s) (h.unionPair (h.successor (b (U s))) (h.successor (h.domain s)))
  have ca : h.ClassMap A := h.classMap_unionPair h.classMap_range
    (h.classMap_unionPair ((cu.comp h bc).comp h h.classMap_successor) (h.classMap_domain.comp h h.classMap_successor))
  obtain ⟨t,ct,rec⟩ := ModelOps.ordinal_recursion h (ca.comp h h.classMap_ordinalBound)
  have ot (a : M) (oa : OrdinalIn r a) : OrdinalIn r (t a) := by
    obtain ⟨s,_,_,_,step⟩ := rec a oa
    exact step ▸ h.ordinalBound_ordinal (A s)
  have stage (a : M) (oa : OrdinalIn r a) :
      r a (t a) ∧ (∀ i, r i a → r (t i) (t a)) ∧
      (∀ f, ¬ Injection h (vertices (t a)) X f) ∧
      ∀ i, r i a → ∀ f, ¬ Injection h (vertices (t a)) (vertices (t i)) f := by
    obtain ⟨s,_,fs,val,step⟩ := rec a oa
    have index (i : M) (ia : r i a) : r (t i) (h.range s) := h.mem_range.2 ⟨i,val i ia ▸ h.entry_value fs ia⟩
    have above (x : M) (ox : OrdinalIn r x) (m : r x (A s)) : r x (t a) := step ▸ h.lt_ordinalBound ox m
    have au := above a oa (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inr ((h.mem_successor _ _).2 (Or.inl (h.domain_of_function fs).symm))))))
    have big := above _ (large (U s)).1 (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inl ((h.mem_successor _ _).2 (Or.inl rfl))))))
    have no {Z : M} (sub : SubsetOf r Z (U s)) (f : M) (inj : Injection h (vertices (t a)) Z f) : False :=
      (large (U s)).2 _ (ot a oa) (Or.inl big) f
        ⟨h.IsFunction_of_values inj.func (fun _ hx => sub _ (h.value_mem inj.func hx)),inj.inj⟩
    refine ⟨au,fun i ia => above _ (ot i (Model.ordinal_mem oa ia)) (h.mem_unionPair.2 (Or.inl (index i ia))),
      fun f => no (fun _ hx => h.mem_unionPair.2 (Or.inl hx)) f,?_⟩
    intro i hi
    have m := (h.mem_classImage vc _ _).2 ⟨t i,index i hi,rfl⟩
    exact fun f => no (fun _ hx => h.mem_unionPair.2 (Or.inr ((h.mem_unionSet _ _).2 ⟨vertices (t i),m,hx⟩))) f
  exact ⟨t,ct,ot,fun a oa => (stage a oa).1,fun a oa => (stage a oa).2.1,
    fun a oa => (stage a oa).2.2.1,fun a oa => (stage a oa).2.2.2⟩

end
end Cotorsion.GBC.Wilson.ModelOps
