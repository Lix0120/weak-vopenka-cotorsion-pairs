import WvpCpc.GBC.GraphModuleFunctor
import WvpCpc.GBC.IntegerRing
import WvpCpc.GBC.WilsonWordExtension

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h) (R : RingFields M)
noncomputable section

private def supported (p : M) := ∃ w, r w (N.words (h.first p)) ∧ ∀ i, r i (h.first p) → h.value (h.second p) i ≠ R 1 → r i (h.range w)

private theorem supported_class : {p | supported N R p} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .exIn 5 (v 3) (.allIn 6 (v 0) (((SetFormula.eq (.app (v 1) (v 6)) (v 2)).imp .falsum).imp
    (.ex 7 (.mem (.pair (v 7) (v 6)) (v 5)))))
  let fs : Fin 4 → M → M := ![h.first,h.second,fun _ => R 1,N.words ∘ h.first]
  have F := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first
    | exact h.classMap_first | exact h.classMap_second | exact h.classMap_const _ | exact h.classMap_first.comp h N.words_class)
  convert F using 1
  ext p
  simp only [Set.mem_setOf_eq,φ,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,v,supported,h.mem_range,h.graphEntry_iff]
  rfl

/-- Internally finitely supported coefficient functions on I. -/
def carrier (I : M) := h.classSection (supported_class N R) I (h.functions I (R 0))

theorem carrier_class : h.ClassMap (carrier N R) := h.classMap_classSection _ h.classMap_id (ModelOps.classMap_functions h h.classMap_id (h.classMap_const _))

theorem mem_carrier {I v : M} : r v (carrier N R I) ↔ GraphModuleFunctor.FiniteSupport (R:=R) N I v := by
  simp only [carrier,h.mem_classSection,h.mem_functions,Set.mem_setOf_eq,supported,h.first_pair,h.second_pair,GraphModuleFunctor.FiniteSupport]

theorem isFunction {I v : M} (hv : r v (carrier N R I)) : IsFunction r I (R 0) v := ((mem_carrier N R).1 hv).1

theorem word_range {n I v x : M} (fv : IsFunction r n I v) : r x (h.range v) ↔ ∃ i, r i n ∧ h.value v i = x := by
  rw [h.mem_range]
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨a,b,ha,_,p⟩ := fv.1 _ (h.graphEntry_iff.1 e)
    have eqn := h.opair_inj (h.ordered_iff.1 p : h.opair i x = h.opair a b)
    exact ⟨i,eqn.1 ▸ ha,h.value_eq_of_entry fv (eqn.1 ▸ ha) e⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,h.entry_value fv hi⟩

theorem common_support {I v w : M} (hv : r v (carrier N R I)) (hw : r w (carrier N R I)) :
    ∃ d, r d (N.words I) ∧ ∀ i, r i I → (h.value v i ≠ R 1 ∨ h.value w i ≠ R 1) → r i (h.range d) := by
  obtain ⟨_,b,hb,ev⟩ := (mem_carrier N R).1 hv
  obtain ⟨_,c,hc,ew⟩ := (mem_carrier N R).1 hw
  obtain ⟨n,hn,fb⟩ := N.mem_words.1 hb
  obtain ⟨m,hm,fc⟩ := N.mem_words.1 hc
  obtain ⟨k,hk,nk,d,fd,pre,j,fj,map⟩ := N.combine hn fb hm fc
  refine ⟨d,N.mem_words.2 ⟨k,hk,fd⟩,fun i hi ne => (word_range fd).2 ?_⟩
  rcases ne with xv | xw
  · obtain ⟨s,hs,es⟩ := (word_range fb).1 (ev i hi xv)
    exact ⟨s,nk _ hs,(pre s hs).trans es⟩
  · obtain ⟨s,hs,es⟩ := (word_range fc).1 (ew i hi xw)
    exact ⟨h.value j s,h.value_mem fj hs,(map s hs).trans es⟩

theorem empty_word (I : M) : ∃ w, r w (N.words I) := by
  have f := h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim (C:= r (h.value (h.identity h.emptySet) x) I))
  exact ⟨_,N.mem_words.2 ⟨_,N.zero,f⟩⟩

theorem singleton_word {I i : M} (hi : r i I) : ∃ w, r w (N.words I) ∧ r i (h.range w) := by
  have f := h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim (C:= r (h.value (h.identity h.emptySet) x) I))
  obtain ⟨w,fw,_,ew⟩ := Word.snoc f hi
  exact ⟨w,N.mem_words.2 ⟨_,N.succ N.zero,fw⟩,(word_range fw).2 ⟨_,(h.mem_successor _ _).2 (Or.inl rfl),ew⟩⟩

end
end Cotorsion.GBC.InternalModule.FreeModule
