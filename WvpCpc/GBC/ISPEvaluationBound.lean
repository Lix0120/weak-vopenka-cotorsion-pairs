import WvpCpc.GBC.ISPGenericTheorem

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section

theorem checked_cardLE {A B : M} (cnt : CardLE h A B) : CardLE g.extension_model (g.checked C A) (g.checked C B) := by
  obtain ⟨f,ff,inj⟩ := cnt
  refine ⟨_,g.checked_function C ff,?_⟩
  intro x mx y my equal
  obtain ⟨a,ma,rfl⟩ := (g.mem_check C).1 mx
  obtain ⟨b,mb,rfl⟩ := (g.mem_check C).1 my
  change g.extension_model.value (g.checked C f) (g.checked C a)=g.extension_model.value (g.checked C f) (g.checked C b) at equal
  rw [g.checked_value C ff ma,g.checked_value C ff mb] at equal
  exact congrArg (g.checked C) (inj a ma b mb (g.check_injective C equal))

/-- On a ground set of names, evaluation in a generic filter has a material graph in the extension. -/
theorem evaluation_on (D : M) :
    ∃ f, ∀ x, r x D → g.extension_model.value f (g.checked C x)=g.val x := by
  let W := g.extension_model
  let c := orderedName_class (P:=P) C.definable h.classMap_id
  let A := h.classImage c D
  let f := g.val (h.product A P.carrier)
  have pair (a : M) : g.val (P.orderedName (C.name a) a)=W.opair (g.checked C a) (g.val a) :=
    W.ordered_iff.1 (g.val_ordered _ _)
  have graph (i y : g.Extension) : GraphEntry g.member f i y ↔ ∃ x, r x D ∧ i=g.checked C x ∧ y=g.val x := by
    rw [W.graphEntry_iff,g.member_val]
    constructor
    · rintro ⟨u,q,raw,_,eq⟩
      obtain ⟨a,ma,e⟩ := (h.mem_classImage c _ _).1 (h.pair_mem_product.1 raw).1
      change P.orderedName (C.name a) a=u at e
      cases e
      obtain ⟨aa,bb⟩ := W.opair_inj (eq.trans (pair a))
      exact ⟨a,ma,aa,bb⟩
    · rintro ⟨a,ma,rfl,rfl⟩
      obtain ⟨q,mq⟩ := g.inhabited
      exact ⟨_,q,h.pair_mem_product.2 ⟨(h.mem_classImage c _ _).2 ⟨a,ma,rfl⟩,g.typed mq⟩,mq,(pair a).symm⟩
  refine ⟨f,fun x mx => W.value_of_single_entry ((graph _ _).2 ⟨x,mx,rfl,rfl⟩) ?_⟩
  intro y my
  obtain ⟨a,_,e,e'⟩ := (graph _ _).1 my
  exact e'.trans (congrArg g.val (g.check_injective C e).symm)

/-- The cardinality of an evaluated name is bounded by the checked ground domain of the name. -/
theorem val_cardLE (a : M) : CardLE g.extension_model (g.val a) (g.checked C (h.domain a)) := by
  let W := g.extension_model
  obtain ⟨f,ev⟩ := g.evaluation_on C (h.domain a)
  let cf := (W.classMap_const f).apply W W.classMap_id
  apply (CardLE.of_subset ?_).trans (CardLE.image_le (X:=g.checked C (h.domain a)) cf)
  intro z mz
  obtain ⟨x,q,e,_,rfl⟩ := g.member_val.1 mz
  have md := h.mem_domain.2 ⟨q,h.graphEntry_iff.2 e⟩
  exact (W.mem_classImage cf _ _).2 ⟨g.checked C x,(g.checked_mem C).2 md,ev x md⟩

end
end Cotorsion.GBC.ForcingOrder.Generic
