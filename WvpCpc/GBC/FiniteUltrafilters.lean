import WvpCpc.GBC.WilsonFilterExtension
import WvpCpc.GBC.FiniteCardinality
import WvpCpc.GBC.ExtensionCodes

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def FilterOn.fiberOf (A : M) {f : M → M} (cf : h.ClassMap f) (y : M) := h.classSection ((h.classMap_second.comp h cf).equalizer h h.classMap_first) y A

theorem FilterOn.mem_fiberOf {A y x : M} {f : M → M} (cf : h.ClassMap f) : r x (fiberOf A cf y) ↔ r x A ∧ f x=y := by
  simp only [fiberOf,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair,Function.comp_apply]

theorem FilterOn.fiberOf_class {A y : M → M} {f : M → M} (ca : h.ClassMap A) (cf : h.ClassMap f) (cy : h.ClassMap y) :
    h.ClassMap (fun t => fiberOf (A t) cf (y t)) :=
  h.classMap_classSection ((h.classMap_second.comp h cf).equalizer h h.classMap_first) cy ca

theorem UltraOn.one_of_cover {I U A B C : M} (u : UltraOn h I U) (ca : r C U) (aI : SubsetOf r A I) (bI : SubsetOf r B I)
    (sub : ∀ x, r x C → r x A ∨ r x B) : r A U ∨ r B U := by
  obtain ba|ba := u.decide A aI
  · exact Or.inl ba
  · exact Or.inr (u.mono _ (u.inter _ ca _ ba) _ (fun x hx => (sub _ (h.mem_interSet.1 hx).1).resolve_left (h.mem_diffSet.1 (h.mem_interSet.1 hx).2).2) bI)

/-- An ultrafilter takes a constant value on a large set for every internal finite-valued map. -/
theorem UltraOn.finite_value (N : NaturalNumbers h) {I U A Y n e : M} (u : UltraOn h I U) (large : r A U) (hn : r n N.set)
    (enum : Surjection h n Y e) {f : M → M} (cf : h.ClassMap f) (mem : ∀ x, r x A → r (f x) Y) :
    ∃ y, r y Y ∧ r (FilterOn.fiberOf A cf y) U := by
  let values := h.value e
  have cv : h.ClassMap values := (h.classMap_const e).apply h h.classMap_id
  let T := {p | r (f (h.second p)) (h.classImage cv (h.first p))}
  have ct : T ∈ classes := (h.classMap_second.comp h cf).membership h (h.classMap_classImage cv h.classMap_first)
  let pre (k : M) := h.classSection ct k A
  have pc : h.ClassMap pre := h.classMap_classSection ct h.classMap_id (h.classMap_const A)
  have ep (k x : M) : r x (pre k) ↔ r x A ∧ ∃ j, r j k ∧ h.value e j=f x := by
    simp only [pre,h.mem_classSection,T,Set.mem_setOf_eq,h.first_pair,h.second_pair,h.mem_classImage,values]
  have aI := u.sets _ large
  by_contra! no
  let P := {k | ¬(SubsetOf r k n ∧ r (pre k) U)}
  have cp : P ∈ classes := h.class_neg (h.class_conj (h.subset_class h.classMap_id (h.classMap_const n)) (pc.membership h (h.classMap_const U)))
  have z : h.emptySet ∈ P := by
    rintro ⟨_,hz⟩
    obtain ⟨x,hx⟩ := u.nonempty hz
    obtain ⟨j,hj,_⟩ := ((ep _ _).1 hx).2
    exact h.not_mem_empty _ hj
  have step (k : M) (_ : r k N.set) (ih : k ∈ P) : h.successor k ∈ P := by
    rintro ⟨sn,sf⟩
    have kn := sn k ((h.mem_successor _ _).2 (Or.inl rfl))
    have sub : SubsetOf r k n := fun x m => sn x ((h.mem_successor _ _).2 (Or.inr m))
    apply (u.one_of_cover sf (fun x m => aI x ((ep _ _).1 m).1) (fun x m => aI x ((FilterOn.mem_fiberOf cf).1 m).1) ?_).elim
      (fun t => ih ⟨sub,t⟩) (no _ (h.value_mem enum.func kn))
    intro x hx
    obtain ⟨xm,j,hj,eqn⟩ := (ep _ _).1 hx
    rcases (h.mem_successor _ _).1 hj with rfl|m
    · exact Or.inr ((FilterOn.mem_fiberOf cf).2 ⟨xm,eqn.symm⟩)
    · exact Or.inl ((ep _ _).2 ⟨xm,j,m,eqn⟩)
  have fin := N.induction_class cp z step n hn
  apply fin ⟨fun _ m => m,u.mono _ large _ (fun x mx => (ep _ _).2 ⟨mx,enum.onto _ (mem x mx)⟩)
    (fun x mx => aI x ((ep _ _).1 mx).1)⟩

end
end Cotorsion.GBC.Wilson
