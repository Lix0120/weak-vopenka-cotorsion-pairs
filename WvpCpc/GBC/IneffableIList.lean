import WvpCpc.GBC.IneffableClass

namespace Cotorsion.GBC.MaterialIneffable
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h}
noncomputable section

/-- The graph of a list whose domain is the class I of completely ineffable cardinals. -/
def listGraph (U : I N → M) : Set M := {p | ∃ i : I N, p=h.opair i.val (U i)}

theorem rel_listGraph {U : I N → M} {ξ y : M} : Rel r (listGraph U) ξ y ↔ ∃ hi : ξ∈I N, y=U ⟨ξ,hi⟩ := by
  rw [h.rel_iff]
  constructor
  · rintro ⟨⟨i,hi⟩,e⟩
    obtain ⟨eq,ey⟩ := h.opair_inj e
    change ξ=i at eq
    subst i
    exact ⟨hi,ey⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨⟨_,hi⟩,rfl⟩

theorem listGraph_classValue {U : I N → M} (cU : listGraph U ∈ classes) : h.ClassMap (h.classValue (listGraph U)) := by
  apply h.classMap_classValue cU
  intro x y z e f
  obtain ⟨_,rfl⟩ := rel_listGraph.1 e
  obtain ⟨_,rfl⟩ := rel_listGraph.1 f
  rfl

theorem listGraph_value {U : I N → M} {ξ : M} (hi : ξ ∈ I N) :
    h.classValue (listGraph U) ξ=U ⟨ξ,hi⟩ := by
  have e := (rel_listGraph (y:=U ⟨ξ,hi⟩)).2 ⟨hi,rfl⟩
  exact (rel_listGraph.1 (h.classValue_rel ⟨_,e⟩)).choose_spec

end
end Cotorsion.GBC.MaterialIneffable
