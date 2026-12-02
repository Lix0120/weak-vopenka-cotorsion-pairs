import WvpCpc.GBC.WordCollapse
import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section
open scoped Classical

/-- Recursion on finite conditions, including words of nonstandard finite length. -/
theorem word_fold (X start : M) {next : M → M → M}
    (cn : ∀ {a b : M → M}, h.ClassMap a → h.ClassMap b → h.ClassMap (fun p => next (a p) (b p))) :
    ∃ f : M → M, h.ClassMap f ∧ (∀ w, IsFunction r h.emptySet X w → f w=start) ∧
      ∀ n, r n N.set → ∀ w, IsFunction r (h.successor n) X w → f w = next (f (h.restrict w n)) (h.value w n) := by
  let prev (w : M) := h.unionSet (h.domain w)
  let prevClass := h.classMap_domain.comp h h.classMap_unionSet
  let pred := h.classMap_second.comp h prevClass
  let step (p : M) := if h.domain (h.second p) = h.emptySet then start else
    next (h.value (h.value (h.first p) (prev (h.second p))) (h.restrict (h.second p) (prev (h.second p)))) (h.value (h.second p) (prev (h.second p)))
  have cs : h.ClassMap step := Model.ClassMap.ite h ((h.classMap_second.comp h h.classMap_domain).equalizer h (h.classMap_const _))
    (h.classMap_const start) (cn ((h.classMap_first.apply h pred).apply h (h.classMap_restrict h.classMap_second pred)) (h.classMap_second.apply h pred))
  let stage (s : M) := h.table step cs s (N.words X)
  have cstage : h.ClassMap stage := cs.table h (h.classMap_const (N.words X))
  obtain ⟨g,cg,rec⟩ := ModelOps.ordinal_recursion h cstage
  let f (w : M) := h.value (g (h.domain w)) w
  have eq (n w : M) (mn : r n N.set) (fw : IsFunction r n X w) : ∃ s,
      (∀ i, r i n → h.value s i=g i) ∧ f w=step (h.opair s w) := by
    obtain ⟨s,_,_,ev,gs⟩ := rec n (Model.ordinal_mem N.ordinal mn)
    exact ⟨s,ev,by simp only [f,h.domain_of_function fw,gs,stage,h.table_val _ _ _ _ (N.mem_words.2 ⟨n,mn,fw⟩)]⟩
  refine ⟨f,(h.classMap_domain.comp h cg).apply h h.classMap_id,?_,?_⟩
  · intro w fw
    obtain ⟨s,_,e⟩ := eq _ w N.zero_mem fw
    simpa only [step,h.second_pair,h.domain_of_function fw,if_pos rfl] using e
  · intro n mn w fw
    obtain ⟨s,ev,e⟩ := eq _ w (N.succ mn) fw
    have m := (h.mem_successor n n).2 (Or.inl rfl)
    have ne : h.successor n ≠ h.emptySet := fun eqn => h.not_mem_empty n (eqn ▸ m)
    have fr := h.restrict_function (f := w) (A := n) (fun i mi => h.value_mem fw ((h.mem_successor _ _).2 (Or.inr mi)))
    simpa only [step,h.first_pair,h.second_pair,prev,h.domain_of_function fw,if_neg ne,h.union_successor (Model.ordinal_mem N.ordinal mn),ev n m,
      f,h.domain_of_function fr] using e

end
end Cotorsion.GBC.Wilson.NaturalNumbers
