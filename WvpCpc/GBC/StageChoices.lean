import WvpCpc.GBC.Homomorphisms

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

theorem code_injective : Function.Injective (code h) := by
  intro X Y e
  simpa using congrArg (readFields h) e

namespace Diagram
theorem code_injective : Function.Injective (code h) := by
  have inj (a b c d : M) : h.opair a b = h.opair c d ↔ a = c ∧ b = d := ⟨h.opair_inj,fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩
  rintro ⟨i,u,z,a,s,e,p⟩ ⟨i',u',z',a',s',e',p'⟩ H
  simpa [code,inj] using H

structure Choices (C : Fin 2 → Set M) (R : RingFields M) where
  extension : M → M
  limit : M → M
  extension_class : h.ClassMap extension
  limit_class : h.ClassMap limit
  extension_spec : ∀ X, IsModule h C R X → InternalModule.code h X ∉ C 0 →
    ∃ K E : Fields M, ∃ j p, extension (InternalModule.code h X) = extensionCode h K E j p ∧
      IsModule h C R K ∧ IsModule h C R E ∧ InternalModule.code h K ∈ C 1 ∧ ShortExact h C R K E X j p ∧ ¬ HasSection h C R E X p
  limit_spec : ∀ D, WellFormed h D R → ∃ Y π, limit (D.code h) = node h Y π ∧ D.IsLimit h C R Y π

theorem choices_nonempty (C : Fin 2 → Set M) (R : RingFields M) (hc : ∀ i, C i ∈ classes)
    (ring : RingAxioms h R) (pair : evaluate h C AlgebraFormula.pair (ringList R) (R 0)) :
    Nonempty (Choices h C R) := by
  obtain ⟨G,hG,gs,gd⟩ := nonsplitExtension_choice h C R hc pair
  obtain ⟨e,he,ev⟩ := h.choiceMap hG
  obtain ⟨L,hL,ls,ld⟩ := limit_choice h C R hc ring
  obtain ⟨l,hl,lv⟩ := h.choiceMap hL
  refine ⟨⟨e,l,he,hl,fun X hX hx => ?_,fun D d => ?_⟩⟩
  · obtain ⟨Y,K,E,j,p,eq,_,hk,hE,hb,sh,ns⟩ := gs ((h.rel_iff _).1 (ev _ (gd X hX hx).exists))
    have ee := h.opair_inj eq
    obtain rfl := InternalModule.code_injective h ee.1
    exact ⟨K,E,j,p,ee.2,hk,hE,hb,sh,ns⟩
  · obtain ⟨B,Y,π,eq,H⟩ := ls ((h.rel_iff _).1 (lv _ (ld D d).exists))
    have ee := h.opair_inj eq
    obtain rfl := code_injective h ee.1
    exact ⟨Y,π,ee.2,H⟩

end Diagram
end Cotorsion.GBC.InternalModule
