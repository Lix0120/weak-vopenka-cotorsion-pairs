import WvpCpc.GBC.ClassTheory
import WvpCpc.GBC.CountableHull

namespace Cotorsion.GBC
open Set ClassTheory
universe u v
variable {M : Type u} {C : Type v} {r : M → M → Prop} {c : C → Set M}
variable {T : ClassHull M C}

theorem ClassHull.IsElementary.elementary (E : T.IsElementary r c) {k n} (φ : Elementary k n)
    (K : Fin k → T.classes) (x : Fin n → T.sets) :
    φ.realize (T.mem r) (T.pred c ∘ K) x ↔ φ.realize r (c ∘ (Subtype.val ∘ K)) (Subtype.val ∘ x) := by
  simpa only [Elementary.realize_toClassFormula] using E φ.toClassFormula K x

/-- Every two-sorted elementary substructure of a GBC model satisfies GBC. -/
theorem ClassHull.IsElementary.model (E : T.IsElementary r c) (h : Model r (range c)) :
    Model (T.mem r) (range (T.pred c)) := by
  have setAxioms (s : SetAxiom) : s.Holds (T.mem r) := by
    have tr := E.elementary s.formula Fin.elim0 Fin.elim0
    rw [s.realize, s.realize] at tr
    apply tr.2
    cases s with
    | extensional => exact h.extensional
    | empty => exact h.empty
    | pairing => exact h.pairing
    | union => exact h.union
    | powerset => exact h.powerset
    | infinity => exact h.infinity
    | foundation => exact h.foundation
  refine ⟨setAxioms .extensional, setAxioms .empty, setAxioms .pairing, setAxioms .union,
    setAxioms .powerset, setAxioms .infinity, setAxioms .foundation, ?_, ?_, ?_, ?_⟩
  · intro k n φ K hK x
    choose F hF using hK
    have eqn : T.pred c ∘ F = K := funext hF
    rw [← eqn]
    apply (realize_comprehension _ _ _ _ _).1
    apply (E _ F x).2
    apply (realize_comprehension _ _ _ _ _).2
    exact h.comprehension _ _ (fun i => ⟨(F i).1,rfl⟩) _
  · rintro _ ⟨A,rfl⟩
    have tr := E.elementary separation ![A] Fin.elim0
    rw [realize_separation,realize_separation] at tr
    exact tr.2 (h.separation (c A) ⟨A.1,rfl⟩)
  · rintro _ ⟨A,rfl⟩
    have tr := E.elementary replacement ![A] Fin.elim0
    rw [realize_replacement,realize_replacement] at tr
    exact tr.2 (h.replacement (c A) ⟨A.1,rfl⟩)
  · have tr := E (exClass choice.toClassFormula) Fin.elim0 Fin.elim0
    simp only [realize_exClass,Elementary.realize_toClassFormula,realize_choice,
      Function.comp_apply,Fin.cons_zero] at tr
    obtain ⟨_,⟨A,rfl⟩,ha⟩ := h.globalChoice
    obtain ⟨B,hB⟩ := tr.2 ⟨A,ha⟩
    exact ⟨T.pred c B,⟨B,rfl⟩,hB⟩

/-- Downward Löwenheim–Skolem for the sets and classes of an arbitrary GBC model. -/
theorem Model.exists_countable_elementary {classes : Set (Set M)} (h : Model r classes)
    (A : Set M) (B : Set classes) (hA : A.Countable) (hB : B.Countable) :
    ∃ T : ClassHull M classes, A ⊆ T.sets ∧ B ⊆ T.classes ∧ T.sets.Countable ∧
      T.classes.Countable ∧ T.IsElementary r Subtype.val ∧ Model (T.mem r) (range (T.pred Subtype.val)) := by
  haveI : Nonempty M := ⟨h.empty.choose⟩
  obtain ⟨D,hD,_⟩ := h.globalChoice
  haveI : Nonempty classes := ⟨⟨D,hD⟩⟩
  obtain ⟨T,s,t,cs,ct,E⟩ := ClassHull.exists_countable r (Subtype.val : classes → Set M) A B hA hB
  exact ⟨T,s,t,cs,ct,E,E.model (by simpa only [Subtype.range_coe] using h)⟩

end Cotorsion.GBC
