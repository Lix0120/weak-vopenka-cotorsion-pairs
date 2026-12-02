import WvpCpc.GBC.RelationalCollapseThread
import WvpCpc.GBC.WinningLifts

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson Wilson.DirectedSet InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

/-- The section argument of Theorem 3.1 in the coordinates of the augmentation kernel. -/
theorem section_of_reduced_basis {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {J C t : M} {V : InverseSystems h J C} (mt : r t C) (S : V.DifferenceSupports t)
    (k : Coefficients h) (kN : k.naturals=N) (count : CardLE h k.carrier N.set)
    (cb : h.ClassMap S.basis) (obj : ∀ i, r i J → V.obj t i = coefficients k (S.basis i))
    (err : ∀ i, r i J → ∀ x, r x (V.obj t i) → ∀ y, r y (V.obj t i) → S.support i x y=errorSet (h:=h) (S.basis i) x y)
    (sub : ∀ i, r i J → SubsetOf r i (h.first (T.obj b)))
    (basis_mem : ∀ i, r i J → ∀ x, r x (S.basis i) →
      r x (T.presheaf a (L.induced (T.obj b) i)) ∧ x≠restrictElement (h:=h) i (T.distinguished a b))
    (point : ∀ i, r i J → ∀ j, r j J → SubsetOf r i j → ∀ x, r x (S.basis j) → S.point i j x=restrictElement (h:=h) i x)
    (upper : ∀ Z, SubsetOf r Z J → CardLE h Z N.omegaOne → ∃ j, r j J ∧ ∀ i, r i Z → SubsetOf r i j)
    (request : ∀ i, r i J → ∀ v, r v (h.first (T.obj b)) → ∃ j, r j J ∧ SubsetOf r i j ∧ r v j) :
    ∃ f, V.Section t f := by
  subst N
  rcases S.section_or_collapse_of_errors k mt count cb obj err upper request with sec | thread
  · exact sec
  · let e := Classical.choice thread
    have stage {p : M} (mp : r p (k.naturals.words (h.first (T.obj b)))) := e.stage_mem p mp
    have label {p : M} (mp : r p (k.naturals.words (h.first (T.obj b)))) := basis_mem _ (stage mp) _ (e.label_mem p mp)
    have eqn := T.collapse_thread_eq oa ob inc e.stage_class e.label_class (fun _ mp => sub _ (stage mp)) (fun _ mp => (label mp).1)
      e.cover (fun p mp q mq pq => by
        obtain ⟨ij,val⟩ := e.extend p mp q mq pq
        exact ⟨ij,val.symm.trans (point _ (stage mp) _ (stage mq) ij _ (e.label_mem q mq))⟩)
    have empty := k.naturals.empty_word (h.first (T.obj b))
    exact ((label empty).2 (eqn _ empty)).elim

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
