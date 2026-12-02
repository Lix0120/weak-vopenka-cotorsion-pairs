import WvpCpc.GBC.BondingMaps
import WvpCpc.GBC.KernelSequence

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace Model
theorem empty_mem_ordinal {a : M} (ha : OrdinalIn r a) (ne : a ≠ h.emptySet) : r h.emptySet a := by
  rcases h.ordinal_trichotomy h.empty_ordinal ha with e | e | e
  · exact e
  · exact (ne e.symm).elim
  · exact (h.not_mem_empty _ e).elim

include h in
theorem first_ordinal {A : Set M} (hA : A ∈ classes) (ne : ∃ a, OrdinalIn r a ∧ a ∈ A) :
    ∃ a, OrdinalIn r a ∧ a ∈ A ∧ ∀ i, r i a → i ∉ A := by
  let p : Elementary 1 1 := (Elementary.ordinal 0).conj (.pred 0 0)
  have H := h.comprehension p (fun _ => A) (fun _ => hA) Fin.elim0
  have e : p.classOf r (fun _ => A) Fin.elim0 = {a | OrdinalIn r a ∧ a ∈ A} := by ext; simp [p,Elementary.classOf,Elementary.realize,Set.mem_def]
  have memA : {a | OrdinalIn r a ∧ a ∈ A} ∈ classes := e ▸ H
  obtain ⟨a,⟨oa,aa⟩,mini⟩ := h.class_foundation memA ne
  exact ⟨a,oa,aa,fun i hi iA => mini i hi ⟨ordinal_mem oa hi,iA⟩⟩
end Model

namespace InternalModule.Diagram
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
noncomputable section
open scoped Classical

def rootArrow (h : Model r classes) (G : Set M) (X₀ : Fields M) (a : M) :=
  if a = h.emptySet then h.identity (X₀ 0) else towerMap h G h.emptySet a

def stageKernel (h : Model r classes) (R : RingFields M) (G : Set M) (X₀ : Fields M) (a : M) :=
  kernel h R (towerObject h G a) X₀ (rootArrow h G X₀ a)

namespace IsRecursion
variable (T : IsRecursion c hc X₀ G)
include T

theorem root_linear (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) :
    Linear h (R 0) (towerObject h G a) X₀ (rootArrow h G X₀ a) := by
  by_cases e : a = h.emptySet
  · subst a
    simpa only [rootArrow,if_pos rfl,T.base] using Linear.identity h X₀ hX
  · simpa only [rootArrow,if_neg e,T.base] using T.linear hX ha (h.empty_mem_ordinal ha e)

theorem root_surjective (ring : RingAxioms h R) (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) (x : M) (hx : r x (X₀ 0)) :
    ∃ y, r y (towerObject h G a 0) ∧ h.value (rootArrow h G X₀ a) y = x := by
  by_cases e : a = h.emptySet
  · subst a
    rw [T.base]
    exact ⟨x,hx,by simp [rootArrow,h.identity_value hx]⟩
  · have h0 : r x (towerObject h G h.emptySet 0) := T.base ▸ hx
    simpa only [rootArrow,if_neg e] using T.bonding_surjective ring hX ha (h.empty_mem_ordinal ha e) h0

theorem root_sequence (ring : RingAxioms h R) (hX : RightModule h R X₀) {a : M} (ha : OrdinalIn r a) :
    IsModule h C R (stageKernel h R G X₀ a) ∧ ShortExact h C R (stageKernel h R G X₀ a) (towerObject h G a) X₀
      (h.identity (stageKernel h R G X₀ a 0)) (rootArrow h G X₀ a) :=
  ⟨(isModule_iff_rightModule h C R _).2 (kernel_module h ring (T.module hX ha) hX (T.root_linear hX ha)),
    (shortExact_iff h C).2 (kernel_exact h (T.module hX ha) hX (T.root_linear hX ha) (T.root_surjective ring hX ha))⟩

/-- A splitting successor gives the first stage in the left class and its short exact sequence onto the starting module. -/
theorem first_left_of_section (ring : RingAxioms h R) (hX : RightModule h R X₀)
    (section_exists : ∃ a, OrdinalIn r a ∧ HasSection h C R (towerObject h G (h.successor a)) (towerObject h G a) (towerMap h G a (h.successor a))) :
    ∃ η, OrdinalIn r η ∧ InternalModule.code h (towerObject h G η) ∈ C 0 ∧
      (∀ i, r i η → InternalModule.code h (towerObject h G i) ∉ C 0) ∧
      IsModule h C R (stageKernel h R G X₀ η) ∧ ShortExact h C R (stageKernel h R G X₀ η) (towerObject h G η) X₀
        (h.identity (stageKernel h R G X₀ η 0)) (rootArrow h G X₀ η) := by
  classical
  have ee (a : M) (ha : OrdinalIn r a) : h.first (h.classValue G a) = InternalModule.code h (towerObject h G a) := by
    have n := (T.stages a ha).1.unique (h.classValue_rel (T.stages a ha).1.exists) (T.node_rel hX ha)
    exact (congrArg h.first n).trans (h.first_pair _ _)
  obtain ⟨a,ha,s⟩ := section_exists
  have inA : InternalModule.code h (towerObject h G a) ∈ C 0 := by
    by_contra fail
    obtain ⟨_,_,_,_,_,ns⟩ := T.successor_exact hX ha fail
    exact ns s
  have mem := (T.nodeMap_class.comp h h.classMap_first).preimage h hc
  obtain ⟨η,oη,hη,mini⟩ := h.first_ordinal mem ⟨a,ha,show h.first (h.classValue G a) ∈ C 0 from ee a ha ▸ inA⟩
  refine ⟨η,oη,ee η oη ▸ hη,fun i hi hI => mini i hi ?_,T.root_sequence ring hX oη⟩
  change h.first (h.classValue G i) ∈ C 0
  exact ee i (Model.ordinal_mem oη hi) ▸ hI

end IsRecursion
end
end InternalModule.Diagram
end Cotorsion.GBC
