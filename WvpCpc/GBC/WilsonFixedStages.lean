import WvpCpc.GBC.WilsonTowerHistory

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace LocalEmbedding
variable {V W j : M} (J : LocalEmbedding h V W j)

private def functionalFormula : Elementary 0 1 :=
  .all (.all (.all ((Elementary.entry 3 2 1).imp ((Elementary.entry 3 2 0).imp (.eq 1 0)))))

private theorem functionalFormula_iff {T : Type u} (m : T → T → Prop) (a : Fin 1 → T) :
    functionalFormula.realize m Fin.elim0 a ↔ ∀ x y z, GraphEntry m (a 0) x y → GraphEntry m (a 0) x z → y = z := by
  simp [functionalFormula,Elementary.realize]
  rfl

include J in
theorem image_functional {A B F : M} (fu : r F V) (f : IsFunction r A B F) {x y z : M}
    (xy : GraphEntry r (h.value j F) x y) (xz : GraphEntry r (h.value j F) x z) : y = z := by
  let v : Fin 1 → Members V r := ![⟨F,fu⟩]
  have law : functionalFormula.realize (memberRel V r) Fin.elim0 v := by
    apply (functionalFormula_iff _ _).2
    intro t p q a b
    have ga := (entry_absolute J.source).1 a
    have gb := (entry_absolute J.source).1 b
    exact Subtype.ext ((f.2 _ (h.domain_of_function f ▸ h.mem_domain.2 ⟨_,ga⟩)).unique ga gb)
  have jf := h.value_mem J.func fu
  have vxy := pair_parts_mem J.target (J.target _ jf _ (h.graphEntry_iff.1 xy))
  have vxz := pair_parts_mem J.target (J.target _ jf _ (h.graphEntry_iff.1 xz))
  have tr := (functionalFormula_iff _ _).1 ((J.elementary functionalFormula v).1 law)
  exact congrArg Subtype.val (tr ⟨x,vxy.1⟩ ⟨y,vxy.2⟩ ⟨z,vxz.2⟩ ((entry_absolute J.target).2 xy) ((entry_absolute J.target).2 xz))

end LocalEmbedding
namespace TowerHistory
variable (h) (s : M) {g : M → M} (hg : h.ClassMap g)

theorem history_function (a : M) : ∃ B, IsFunction r (h.successor a) B (history h s hg a) := by
  have e := h.table_function (h.classMap_const s |>.pair h (h.classMap_second.comp h hg)) h.emptySet (h.successor a)
  exact ⟨e.choose,e.choose_spec.1⟩

theorem fixed_stage {V W j : M} (J : LocalEmbedding h V W j) {κ i : M} (ik : r i κ)
    (hu : r (history h s hg κ) V) (fixed : h.value j i = i)
    (sub : SubsetOf r (history h s hg (h.successor κ)) (h.value j (history h s hg κ))) :
    h.value j s = s ∧ h.value j (g i) = g i := by
  obtain ⟨B,func⟩ := history_function h s hg κ
  have ix : r i (h.successor κ) := (h.mem_successor _ _).2 (Or.inr ik)
  have e := (mem_history h s hg).2 ⟨i,ix,rfl⟩
  have parts := pair_parts_mem J.source (J.source _ hu _ e)
  have inmap := (J.entry hu parts.1 parts.2).1 (h.graphEntry_iff.2 e)
  rw [fixed] at inmap
  have next := (mem_history h s hg).2 ⟨i,(h.mem_successor _ _).2 (Or.inr ix),rfl⟩
  have same := J.image_functional hu func inmap (h.graphEntry_iff.2 (sub _ next))
  exact h.opair_inj ((J.map_pair parts.2).symm.trans same)

end TowerHistory
end
end Cotorsion.GBC.Wilson
