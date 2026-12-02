import WvpCpc.GBC.ModuleLimits
import WvpCpc.GBC.ProjectionFamily

namespace Cotorsion.GBC.InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
variable (D : Diagram M) (R : RingFields M)

def IsCone (X : Fields M) (F : M) : Prop :=
  (∀ i, r i D.I → Linear h (R 0) X (D.stage h i) (h.value F i)) ∧
    ∀ i, r i D.I → ∀ j, r j D.I → r (h.opair i j) D.E → ∀ x, r x (X 0) →
      h.value (D.transition h i j) (h.value (h.value F j) x) = h.value (h.value F i) x

variable {h D R}
theorem IsCone.setCone {X : Fields M} {F : M} (H : D.IsCone h R X F) : h.IsSetCone D.I D.U D.E D.P (X 0) F :=
  ⟨fun i hi => (H.1 i hi).func,H.2⟩

namespace Operations
variable (o : D.Operations h R)

theorem projectionCone :
    ∃ F, D.IsCone h R o.fields F ∧
      ∀ i, r i D.I → ∀ x, r x (D.limitCarrier h) → h.value (h.value F i) x = h.value x i := by
  obtain ⟨F,_,hc,ev⟩ := h.exists_projectionFamily D.I D.U D.E D.P
  refine ⟨F,⟨fun i hi => ⟨hc.1 i hi,fun x hx y hy => ?_,fun a ha x hx => ?_⟩,hc.2⟩,ev⟩
  · exact (ev i hi _ (o.add_mem hx hy)).trans ((o.add_val x hx y hy i hi).trans
      (congrArg₂ (h.bin (h.value D.A i)) (ev i hi _ hx).symm (ev i hi _ hy).symm))
  · exact (ev i hi _ (o.smul_mem ha hx)).trans ((o.smul_val a ha x hx i hi).trans
      (congrArg (h.bin (h.value D.S i) a) (ev i hi _ hx).symm))

theorem existsUnique_linearLift {X : Fields M} (src : RightModule h R X) {F : M} (hc : D.IsCone h R X F) :
    ∃! g, Linear h (R 0) X o.fields g ∧ ∀ x, r x (X 0) → h.Lifts D.I F x (h.value g x) := by
  obtain ⟨g,⟨hg,ev⟩,uniq⟩ := h.existsUnique_limitLift hc.setCone
  have hg' {x : M} (hx : r x (X 0)) : r (h.value g x) (D.limitCarrier h) := h.value_mem hg hx
  have lin : Linear h (R 0) X o.fields g := by
    refine ⟨hg,fun x hx y hy => ?_,fun a ha x hx => ?_⟩
    · have hxy := h.bin_mem src.add_func hx hy
      apply h.section_ext (hg' hxy) (o.add_mem (hg' hx) (hg' hy))
      intro i hi
      rw [ev _ hxy _ hi,o.add_val _ (hg' hx) _ (hg' hy) _ hi,ev _ hx _ hi,ev _ hy _ hi]
      exact (hc.1 i hi).map_add _ hx _ hy
    · have hax := h.bin_mem src.smul_func ha hx
      apply h.section_ext (hg' hax) (o.smul_mem ha (hg' hx))
      intro i hi
      rw [ev _ hax _ hi,o.smul_val _ ha _ (hg' hx) _ hi,ev _ hx _ hi]
      exact (hc.1 i hi).map_smul _ ha _ hx
  exact ⟨g,⟨lin,ev⟩,fun f hf => uniq f ⟨hf.1.func,hf.2⟩⟩

end Operations

/-- A set-indexed diagram of internal right modules has an internal limit in every GBC model. -/
theorem exists_limit (C : Fin 2 → Set M) (ring : RingAxioms h R) (d : D.WellFormed h R) :
    ∃ Y : Fields M, ∃ π, IsModule h C R Y ∧ D.IsCone h R Y π ∧
      ∀ X : Fields M, IsModule h C R X → ∀ F, D.IsCone h R X F →
        ∃! g, Linear h (R 0) X Y g ∧ ∀ i, r i D.I → ∀ x, r x (X 0) →
          h.value (h.value π i) (h.value g x) = h.value (h.value F i) x := by
  obtain ⟨o⟩ := operations_nonempty d
  obtain ⟨π,hπ,eπ⟩ := o.projectionCone
  refine ⟨o.fields,π,(isModule_iff_rightModule h C R _).2 (o.rightModule d ring),hπ,fun X hX F hF => ?_⟩
  obtain ⟨g,⟨hg,eg⟩,uniq⟩ := o.existsUnique_linearLift ((isModule_iff_rightModule h C R X).1 hX) hF
  refine ⟨g,⟨hg,fun i hi x hx => (eπ i hi _ (h.value_mem hg.func hx)).trans (eg x hx i hi)⟩,fun f hf => uniq f ⟨hf.1,fun x hx i hi => ?_⟩⟩
  exact (eπ i hi _ (h.value_mem hf.1.func hx)).symm.trans (hf.2 i hi x hx)

end Cotorsion.GBC.InternalModule.Diagram
