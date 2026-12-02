import WvpCpc.GBC.SectionHistory
import WvpCpc.GBC.EndSections

namespace Cotorsion.GBC.InternalModule.Cofiltration
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {η : M} {T : Cofiltration h R η} {E A : Fields M} {j p : M}
namespace Pushouts
variable (P : Pushouts T E A j p) (hE : RightModule h R E) (hA : RightModule h R A) (seq : ExactSequence h (R 0) (T.K η) E A j p)
include hE hA seq

private theorem next_section (C : Fin 2 → Set M) (ring : RingAxioms h R) (step : T.Step C A)
    (a : M) (ha : OrdinalIn r a) (s : M) (hs : History r P.SectionHistory a s) : ∃ f, Rel r P.SectionHistory s f := by
  classical
  simp_rw [P.rel_history,h.history_domain hs]
  by_cases aη : OrdLE r a η
  · have prior (i : M) (hi : r i a) := P.previous_section ha aη hs hi
    by_cases az : a = h.emptySet
    · subst a
      obtain ⟨f,sf⟩ := P.zero_section hA
      exact ⟨f,fun _ => ⟨sf,fun i hi => (h.not_mem_empty i hi).elim⟩⟩
    let d := h.unionSet a
    by_cases es : h.successor d = a
    · have da : r d a := es ▸ (h.mem_successor _ _).2 (Or.inl rfl)
      have dη : r d η := aη.elim (fun h' => T.ordinal.1 _ h' _ da) (fun e => e ▸ da)
      obtain ⟨f,sf,ef⟩ := P.successor_section hE hA seq C ring step dη (prior d da).1
      rw [es] at sf ef
      refine ⟨f,fun _ => ⟨sf,fun i hi x hx => ?_⟩⟩
      rcases (h.mem_successor _ _).1 (es ▸ hi : r i (h.successor d)) with e | id
      · exact e ▸ ef x hx
      · have c := P.comp hE seq aη (Or.inl da) (Or.inl id) (h.value_mem sf.1.func hx)
        exact c.symm.trans ((congrArg (h.value (P.map i d)) (ef x hx)).trans ((prior d da).2 i id x hx))
    · obtain ⟨f,sf,cf⟩ := P.limit_section hE hA seq aη az es s (fun i hi => (prior i hi).1) (fun i hi => (prior i hi).2)
      exact ⟨f,fun _ => ⟨sf,cf⟩⟩
  · exact ⟨h.emptySet,fun e => (aη e).elim⟩

/-- Internal transfinite choice of compatible linear sections of the pushed-out extensions. -/
theorem top_section (C : Fin 2 → Set M) (ring : RingAxioms h R) (step : T.Step C A) : ∃ f, P.SectionAt η f := by
  obtain ⟨G,_,_,rec⟩ := h.dependent_recursion P.sectionHistory_mem (P.next_section hE hA seq C ring step)
  obtain ⟨u,s,_,hs,ev⟩ := rec η T.ordinal
  obtain ⟨f,hf,_⟩ := u
  have H := P.rel_history.1 (ev f hf)
  rw [h.history_domain hs] at H
  exact ⟨f,(H (Or.inr rfl)).1⟩

end Pushouts

/-- The dual Eklof lemma for set-coded modules and cofiltrations in every model of GBC. -/
theorem orthogonal (T : Cofiltration h R η) (C : Fin 2 → Set M) (ring : RingAxioms h R) (hA : RightModule h R A) (step : T.Step C A) :
    Orthogonal h C R A (T.K η) := by
  intro E mE j p sh
  have hE := (isModule_iff_rightModule h C R E).1 mE
  have seq := (shortExact_iff h C).1 sh
  obtain ⟨P⟩ := T.pushouts_exist E A j p ring hE hA seq
  obtain ⟨f,sf⟩ := P.top_section hE hA seq C ring step
  exact (hasSection_iff h C).2 (P.section_of_top hE hA seq sf)

end Cotorsion.GBC.InternalModule.Cofiltration
