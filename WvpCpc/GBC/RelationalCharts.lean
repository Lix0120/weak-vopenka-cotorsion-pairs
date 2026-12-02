import WvpCpc.GBC.RelationalCollapseThread

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N}
noncomputable section

theorem inclusion_hom {X U : M} (sub : SubsetOf r U (h.first X)) : L.Hom (L.induced X U) X (h.identity U) := by
  apply L.hom_of_partial (Model.IsFunction_mono (h.identity_function U) sub)
  intro s ms t mt ft
  have right := h.identity_function U
  have eqn : h.compose t (h.identity U)=t := h.function_ext (h.compose_function ft right) ft (fun i mi =>
    (h.compose_value ft mi).trans (h.identity_value (h.value_mem ft mi)))
  rwa [eqn]

namespace GenericReverseSystem
variable (T : L.GenericReverseSystem)

def EmbedsInStage (X : M) := ∃ a, OrdinalIn r a ∧ ∃ f, L.Hom X (T.obj a) f ∧ Injection h (h.first X) (h.first (T.obj a)) f

private theorem embeds_class : {X | T.EmbedsInStage X} ∈ classes := by
  apply h.exists_class
  refine h.class_conj (h.classMap_second.preimage h h.ordinalClass_mem) ?_
  apply h.exists_class
  let src := h.classMap_first.comp h h.classMap_first
  let dst := (h.classMap_first.comp h h.classMap_second).comp h T.obj_class
  exact h.class_conj (L.hom_class src dst h.classMap_second)
    (ModelOps.injection_class h (src.comp h h.classMap_first) (dst.comp h h.classMap_first) h.classMap_second)

/-- The small category in §3 before choice of its skeleton. -/
def objects (κ : M) := (h.separation _ (h.class_conj (L.structure_class h.classMap_id) T.embeds_class) (L.structuresOnSubsets κ)).choose

theorem mem_objects {κ X : M} : r X (T.objects κ) ↔ r X (L.structuresOnSubsets κ) ∧ L.Structure X ∧ T.EmbedsInStage X :=
  (h.separation _ (h.class_conj (L.structure_class h.classMap_id) T.embeds_class) (L.structuresOnSubsets κ)).choose_spec X

/-- The presheaf augmentation is onto at each object of the small category. -/
theorem presheaf_nonempty {a κ C : M} (oa : OrdinalIn r a) (mC : r C (T.objects κ)) :
    ∃ z, r z (T.presheaf a C) := by
  obtain ⟨_,sC,b,ob,f,hom,inj⟩ := T.mem_objects.1 mC
  exact ⟨_,T.pull_mem sC hom inj (T.distinguished_mem oa ob)⟩

/-- Each induced substructure of size at most κ has a chart in the small category. -/
theorem exists_chart {κ b U : M} (ob : OrdinalIn r b) (sub : SubsetOf r U (h.first (T.obj b))) (small : CardLE h U κ) :
    ∃ C, r C (T.objects κ) ∧ ∃ f g, L.Hom (L.induced (T.obj b) U) C f ∧ L.Hom C (L.induced (T.obj b) U) g ∧
      (∀ x, r x U → h.value g (h.value f x)=x) ∧ ∀ y, r y (h.first C) → h.value f (h.value g y)=y := by
  let X := L.induced (T.obj b) U
  have sx := L.induced_structure (T.obj b) U
  obtain ⟨f,inj⟩ := small
  have ix : Injection h (h.first X) κ f := by simpa [X] using inj
  obtain ⟨C,mC,sC,F,g,G,left,right⟩ := L.structure_on_subset sx ix
  have Ginj : Injection h (h.first C) (h.first X) g := ⟨G.func,fun x mx y my eqn =>
    (right x mx).symm.trans ((congrArg (h.value f) eqn).trans (right y my))⟩
  have e : T.EmbedsInStage C := ⟨b,ob,h.compose g (h.identity U),G.comp sC (inclusion_hom sub),
    Ginj.then_inj (by simpa [X] using ModelOps.inclusion_injection h sub)⟩
  exact ⟨C,T.mem_objects.2 ⟨mC,sC,e⟩,f,g,F,G,by simpa [X] using left,right⟩

end GenericReverseSystem
end
end Cotorsion.GBC.RelationalLanguage
